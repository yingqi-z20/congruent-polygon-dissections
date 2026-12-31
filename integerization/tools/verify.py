#!/usr/bin/env python3
"""Rebuild and verify the Lean proofs. Requires Python 3.10+ and Lean."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

PROJECT = Path(__file__).resolve().parents[1]
ROOT = PROJECT.parent
MANIFEST = PROJECT / "SOURCE.sha256"
BASE = {"Rounding": PROJECT, "Poly": ROOT / "formal", "Hepta": ROOT / "heptagon5/formal"}
CHECKS = ["Audit.lean", "GoalCheck.lean", "GridCheck.lean", "compat/Poly.lean"]
CONFIG = ["lean-toolchain", "lakefile.toml", "lake-manifest.json",
          "tools/verify.py", "tools/pack.py"]
IMPORT = re.compile(r"^(?:(?:public|private|meta)\s+)*import\s+([\w.]+)", re.M)
PROHIBITED = re.compile(r"\b(?:sorry|sorryAx|admit|unsafe|native_decide|implemented_by|extern)\b")


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def source(mod):
    return BASE[mod.split(".")[0]] / (mod.replace(".", "/") + ".lean")


def closure(entry, roots):
    result, todo = {}, [entry]
    while todo:
        name = todo.pop()
        if name in result:
            continue
        text = source(name).read_text(encoding="utf-8")
        deps = {m for m in IMPORT.findall(text) if m.split(".")[0] in BASE}
        require(all(m.split(".")[0] in roots for m in deps), f"Unexpected import in {name}")
        result[name] = deps
        todo.extend(deps)
    return result


def inputs(poly):
    graph = closure("Rounding", {"Rounding"})
    proofs = {source(n) for n in graph}
    files = {PROJECT / "Rounding.lean"} | set((PROJECT / "Rounding").rglob("*.lean"))
    require(files == proofs, f"Orphaned or missing modules: {files ^ proofs}")
    primary = proofs | {PROJECT / f for f in CONFIG + CHECKS}
    for f in primary:
        require(f.is_file(), f"Missing {f}")
        if f.suffix == ".lean":
            m = PROHIBITED.search(f.read_text(encoding="utf-8"))
            require(m is None, f"Unexpected token in {f}: {m}")
    previous = closure("Poly.Euclidean", {"Poly", "Hepta"}) if poly else {}
    return graph, previous, primary | {source(n) for n in previous}


def digests(files):
    return {str(f.relative_to(ROOT)): sha256(f.read_bytes()).hexdigest() for f in sorted(files)}


def check_manifest(files, poly):
    expected = {}
    for line in MANIFEST.read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        if not poly and not name.startswith(PROJECT.name + "/"):
            continue
        require(name not in expected, f"Repeated entry: {name}")
        expected[name] = digest
    got = digests(files)
    changes = sorted(k for k in set(got) | set(expected) if got.get(k) != expected.get(k))
    require(not changes, f"Missing, altered or unlisted sources: {changes}")
    print(f"Verified {len(got)} SHA-256 checksums.", flush=True)


def run(*cmd, env=None, capture=False):
    if not capture:
        print("+", *map(str, cmd), flush=True)
    result = subprocess.run(cmd, cwd=PROJECT, env=env, text=True, check=False,
                            stdout=subprocess.PIPE if capture else None,
                            stderr=subprocess.STDOUT if capture else None)
    if result.returncode:
        if capture:
            print(result.stdout, flush=True)
        raise SystemExit(f"{cmd[0]} exited with code {result.returncode}")
    return result.stdout


def check_deps(paths):
    pins = json.loads((PROJECT / "lake-manifest.json").read_text())["packages"]
    checked = 0
    for entry in pins:
        d = (PROJECT / ".lake/packages" / entry["name"]).resolve()
        require(d / ".lake/build/lib/lean" in paths, f"Unverified override for {entry['name']}")
        if (d / ".git").exists():
            head = run("git", "-C", d, "rev-parse", "HEAD", capture=True).strip()
            require(head == entry["rev"], f"Unexpected revision of {entry['name']}")
            changed = run("git", "-C", d, "status", "--porcelain", "--untracked-files=no",
                          capture=True).strip()
            require(not changed, f"Modified tracked dependency files in {d}")
            checked += 1
    print(f"Checked {len(pins)} dependency directories and {checked} Git revisions.", flush=True)


def compile_sources(graph, build, env, jobs):
    """Write new oleans using only the specified Lean path."""
    def compile_one(name):
        base = BASE[name.split(".")[0]]
        output = build / (name.replace(".", "/") + ".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        run("lean", "-j1", "-DwarningAsError=true", "-R", base, "-o", output, source(name),
            env=env, capture=True)
        return name

    print(f"Recompiling {len(graph)} modules from source with warnings as errors.", flush=True)
    order = TopologicalSorter(graph)
    order.prepare()
    done, running = 0, set()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while order.is_active():
            running.update(pool.submit(compile_one, m) for m in order.get_ready())
            finished, running = wait(running, return_when=FIRST_COMPLETED)
            for future in finished:
                order.done(future.result())
                done += 1
                if done % 25 == 0 or done == len(graph):
                    print(f"  {done}/{len(graph)} compiled", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--strict", action="store_true", help="rebuild in an empty temporary directory")
    p.add_argument("--fresh", action="store_true", help="replay the library and imports in a fresh kernel")
    p.add_argument("--poly", action="store_true", help="rebuild earlier definitions and check compatibility")
    p.add_argument("--sources-only", action="store_true", help="only verify the source manifest and imports")
    p.add_argument("-j", "--jobs", type=int, default=4)
    args = p.parse_args()
    if args.jobs < 1 or (args.sources_only and (args.strict or args.fresh)):
        p.error("Use positive jobs and do not combine --sources-only with --strict or --fresh")
    start = time.monotonic()
    graph, previous, files = inputs(args.poly)
    check_manifest(files, args.poly)
    print(f"Import closure: {len(graph)} Rounding modules, {len(previous)} compatibility modules.", flush=True)
    if args.sources_only:
        return
    run("lean", "--version")
    run("lake", "build", "+Rounding:olean", env=dict(os.environ, LEAN_NUM_THREADS=str(args.jobs)))
    path = run("lake", "env", "printenv", "LEAN_PATH", capture=True).strip()
    paths = [Path(s).resolve() for s in path.split(os.pathsep) if s]
    check_deps(paths)
    local = (PROJECT / ".lake/build/lib/lean").resolve()
    require(local in paths, "Lake did not add the local build directory")
    with tempfile.TemporaryDirectory(prefix="rounding-") as tmp:
        build = Path(tmp).resolve()
        if args.strict:
            paths.remove(local)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [build] + paths)),
                   LEAN_NUM_THREADS=str(args.jobs))
        if args.strict:
            compile_sources(graph, build, env, args.jobs)
        for file in CHECKS[:-1]:
            run("lean", "-j1", "-DwarningAsError=true", file, env=env)
        if args.poly:
            compile_sources(previous, build, env, args.jobs)
            run("lean", "-j1", "-DwarningAsError=true", CHECKS[-1], env=env)
        if args.fresh:
            run("leanchecker", "--fresh", "--verbose", "Rounding", env=env)
    check_manifest(files, args.poly)
    print(f"All requested checks passed in {time.monotonic()-start:.1f} seconds.", flush=True)


if __name__ == "__main__":
    main()
