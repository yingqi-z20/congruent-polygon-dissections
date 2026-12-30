"""Build on clean Linux runners, transfer only this run's files and replay both kernels."""
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
import sys
import time

from plan import BUILD, EXPORTS, LEAVES, ROOTS

SHARE = Path("share")
BUILD_DIR = Path(".lake/build")
GOAL = "Hepta.no_five_congruent_polygonal_tiles"
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
# Lake/CLI/Check.lean, primitiveTargets for the pinned Lean 4.37.1.
PRIMITIVES = """Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam""".split()
BUILTINS = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]


def run(*args, **kwargs):
    print("+", *args[:10], "..." if len(args) > 10 else "", flush=True)
    sp.run(args, check=True, **kwargs)


def check_settings():
    if json.loads(Path("comparator.json").read_text()) != {
        "challenge_module": "Challenge", "solution_module": "Solution",
        "theorem_names": [GOAL], "permitted_axioms": AXIOMS,
    }:
        raise ValueError("Update the partition and comparison for the new comparator settings")
    if Path("lean-toolchain").read_text().strip() != "leanprover/lean4:v4.37.1":
        raise ValueError("Review the export targets before changing Lean")
    if sp.check_output(["lean", "--short-version"], text=True).strip() != "4.37.1":
        raise ValueError("Unexpected Lean installation")


def export(path, modules, targets):
    with path.open("wb") as out:
        run("lake", "env", "leanexport", *modules, "--", *BUILTINS, *targets,
            *AXIOMS, *PRIMITIVES, stdout=out)
    with path.open("rb") as inp:
        if not inp.readline(4096).startswith(b'{"meta":'):
            raise ValueError(f"Invalid export header in {path}")


def pack(group, existing):
    # Preserve Lake traces, IR and hashes. Exclude all inherited files from
    # each child archive so no branch can overwrite its siblings or the core.
    delta = sorted(p for p in BUILD_DIR.rglob("*") if p.is_file() and p not in existing)
    if not delta:
        raise ValueError(f"No build products for {group}")
    run("tar", "-I", "zstd -T2 -3", "-cf", SHARE / f"{group}.tar.zst",
        "--null", "-T", "-", input=b"".join(os.fsencode(p) + b"\0" for p in delta))


def restore(group):
    run("tar", "--zstd", "--keep-old-files", "-xf", SHARE / f"{group}.tar.zst")


def build(group):
    if group != "core":
        restore("core")
    existing = set(BUILD_DIR.rglob("*")) if group != "core" else set()
    run("lake", "--no-cache", "--fail-fast", "build", *BUILD[group])
    pack(group, existing)
    for name, roots in EXPORTS.get(group, {}).items():
        path = Path(f"{name}.ndjson")
        export(path, BUILD[group], roots)
        run("zstd", "-T2", "-3", path, "-o", SHARE / f"{path}.zst")


def unpack(name):
    path = Path(f"{name}.ndjson")
    run("zstd", "-d", SHARE / f"{path}.zst", "-o", path)
    return path


def digest(path):
    with path.open("rb") as f:
        h = hashlib.file_digest(f, "sha256").hexdigest()
    print(h, path, flush=True)
    return h


def compare():
    for group in BUILD:
        restore(group)
    # Lake rechecks the source and input hashes and builds the remaining joins.
    run("lake", "--no-cache", "--rehash", "--fail-fast", "build", "Challenge", "Solution")
    run("lake", "--no-build", "--rehash", "build", "Challenge", "Solution")
    for module in ["Challenge", "Solution"]:
        export(Path(f"{module}.ndjson"), [module], [GOAL])
    Path("roots.txt").write_text("\n".join(ROOTS) + "\n")
    Path("primitives.txt").write_text("\n".join(PRIMITIVES) + "\n")
    run("lean", "-R", ".github/ci", "-c", "Check.c", ".github/ci/Check.lean")
    run("leanc", "-O2", "-o", "check", "Check.c", "-lLake", "-lLeanExport")
    with Path("joins.ndjson").open("wb") as out:
        run("lake", "env", "./check", "export-joins", stdout=out)
    leaves = [unpack(name) for name in LEAVES]
    run("./check", "audit", *leaves)
    files = [Path(n + ".ndjson") for n in ("Challenge", "Solution", "joins")] + leaves
    write_report("comparison", {p.stem: digest(p) for p in files})
    run("zstd", "-T2", "-3", "joins.ndjson", "-o", SHARE / "joins.ndjson.zst")


def write_report(name, hashes):
    Path("reports").mkdir(exist_ok=True)
    Path(f"reports/{name}.json").write_text(json.dumps({
        "commit": os.environ["GITHUB_SHA"], "sha256": hashes,
    }, indent=2) + "\n")


def replay(name):
    if name != "joins" and name not in LEAVES:
        raise ValueError(name)
    path = unpack(name)
    # The default kernel is single-threaded. Let con-ron use the other CPUs.
    # Neither process loads the project's oleans. Both verdicts are mandatory.
    commands = [
        ["leanchecker", "--from-export", str(path)],
        ["con-ron", "--verified", "--jobs=3", "--progress=120s", str(path)],
    ]
    start = time.monotonic()
    running = {sp.Popen(cmd): cmd[0] for cmd in commands}
    try:
        while running:
            for proc, kernel in list(running.items()):
                code = proc.poll()
                if code is not None:
                    print(f"{name} {kernel} exit={code} seconds={time.monotonic()-start:.1f}",
                          flush=True)
                    del running[proc]
                    if code:
                        raise sp.CalledProcessError(code, proc.args)
            if running:
                time.sleep(5)
    finally:
        for proc in running:
            proc.kill()
            proc.wait()
    write_report(name, {name: digest(path)})


def verdict():
    def load(name):
        report = json.loads(Path(f"reports/{name}.json").read_text())
        if report["commit"] != os.environ["GITHUB_SHA"]:
            raise ValueError(f"Wrong commit in {name}")
        return report["sha256"]

    reference = load("comparison")
    expected = [*LEAVES, "joins"]
    if set(reference) != {*expected, "Challenge", "Solution"}:
        raise ValueError("Incomplete comparison record")
    for name in expected:
        if load(name) != {name: reference[name]}:
            raise ValueError(f"The kernels and the comparison used different files for {name}")
    summary = (f"## {GOAL}\n\nLean and con-ron accepted all {len(expected)} exports. "
               f"Full statement, axiom and coverage checks passed for {os.environ['GITHUB_SHA']}.\n\n"
               f"Solution SHA-256 `{reference['Solution']}`\n\n"
               "Repository verification only. Palomar evaluates submissions separately.\n")
    print(summary)
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as out:
        out.write(summary)


if __name__ == "__main__":
    SHARE.mkdir(exist_ok=True)
    if sys.argv[1] == "verdict":
        verdict()
    else:
        check_settings()
        {"build": build, "compare": compare, "replay": replay}[sys.argv[1]](*sys.argv[2:])
