#!/usr/bin/env python3
"""Rebuild and verify the Lean proofs. Requires Python 3.10+ and Lean."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

PROJECT = Path(__file__).resolve().parents[1]
ROOT = PROJECT.parent
BASE = {"Rounding": ROOT / "integerization", "Poly": ROOT / "formal",
        "Hepta": ROOT / "heptagon5/formal", "Existence": PROJECT}
CONFIG = ["lean-toolchain", "lakefile.toml", "lake-manifest.json",
          "tools/verify.py", "tools/nine_gen.py", "tools/nine_base.py", "Audit.lean"]
IMPORT = re.compile(r"^(?:(?:public|private|meta|all)\s+)*import\s+(?:all +)?([\w.]+)", re.M)
PROHIBITED = re.compile(r"(?m)^\s*axiom\b|\b(?:sorry|sorryAx|admit|unsafe|native_decide|implemented_by|extern)\b")


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def source(mod):
    return BASE[mod.split(".")[0]] / (mod.replace(".", "/") + ".lean")


def closure(entry):
    result, todo = {}, [entry]
    while todo:
        name = todo.pop()
        if name in result:
            continue
        text = source(name).read_text(encoding="utf-8")
        deps = {m for m in IMPORT.findall(text) if m.split(".")[0] in BASE}
        result[name] = deps
        todo.extend(deps)
    return result


def inputs():
    graph = closure("Existence")
    files = {source(n) for n in graph}
    extra = set((PROJECT / "Existence").rglob("*.lean")) - files
    require(not extra, f"Unimported modules: {extra}")
    files.update(PROJECT / f for f in CONFIG)
    for f in files:
        if f.suffix == ".lean":
            match = PROHIBITED.search(f.read_text(encoding="utf-8"))
            require(match is None, f"Unexpected token in {f}: {match}")
    manifest = "".join(f"{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT)}\n"
                       for p in sorted(files))
    return graph, len(files), sha256(manifest.encode()).hexdigest()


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


def compile_sources(graph, build, env, jobs):
    """Write new oleans using only the specified Lean path."""
    def compile_one(name):
        base = BASE[name.split(".")[0]]
        output = build / (name.replace(".", "/") + ".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        run("lean", "-j1", "-s", "65536", "-DwarningAsError=true", "-R", base, "-o", output, source(name),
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
                try:
                    order.done(future.result())
                except BaseException:
                    for f in running:
                        f.cancel()
                    raise
                done += 1
                if done % 25 == 0 or done == len(graph):
                    print(f"  {done}/{len(graph)} compiled", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", "--jobs", type=int, default=1)
    parser.add_argument("--replay", action="store_true",
                        help="also kernel-replay each local module against its imports")
    parser.add_argument("--sources-only", action="store_true", help="print input digest and exit")
    args = parser.parse_args()
    if args.jobs < 1 or (args.replay and args.sources_only):
        parser.error("use positive jobs and do not combine --sources-only with --replay")
    start = time.monotonic()
    graph, count, initial = inputs()
    print(f"{count} files, manifest SHA-256 {initial}", flush=True)
    if args.sources_only:
        return
    # Lake supplies the external libraries. Exclude all four old local builds.
    old = {(p / ".lake/build/lib/lean").resolve() for p in BASE.values()}
    paths = [Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    paths = [p for p in paths if p not in old]
    require(any((p / "Mathlib").is_dir() for p in paths),
            "Missing Mathlib. Run lake exe cache get, then lake env python3 -B tools/verify.py")
    version = run("lean", "--version", capture=True).strip()
    pin = (PROJECT / "lean-toolchain").read_text().strip().split(":v")[-1]
    require(f"version {pin}," in version, f"Expected Lean {pin}, got {version}")
    print(version, flush=True)
    with tempfile.TemporaryDirectory(prefix="polygon-existence-") as tmp:
        build = Path(tmp).resolve()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [build] + paths)),
                   LEAN_NUM_THREADS="1")
        print(f"Clean build, {args.jobs} workers", flush=True)
        compile_sources(graph, build, env, args.jobs)
        run("lean", "-j1", "-s", "65536", "-DwarningAsError=true", "Audit.lean", env=env)
        if args.replay:
            print("Replaying the local modules against their imports", flush=True)
            run("leanchecker", *BASE, env=dict(env, LEAN_NUM_THREADS=str(args.jobs)))
    require(initial == inputs()[2], "Sources changed during verification")
    print(f"All requested checks passed in {time.monotonic() - start:.1f} seconds.", flush=True)


if __name__ == "__main__":
    main()
