#!/usr/bin/env python3
"""Run the local Lean and certificate checks. Requires Python 3.10+."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time


FORMAL = Path(__file__).resolve().parents[1]
ROOT = FORMAL.parent
MANIFEST = FORMAL / "SOURCE.sha256"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def sources():
    """Check byte identity and that the import closure agrees with the list."""
    files = set()
    for line in MANIFEST.read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        path = ROOT / name
        require(path.resolve().is_relative_to(ROOT), f"Outside package: {path}")
        require(path.is_file(), f"Missing source: {path}")
        require(path not in files, f"Repeated source: {path}")
        require(digest == hashlib.sha256(path.read_bytes()).hexdigest(),
                f"Source checksum mismatch: {path}")
        files.add(path)

    proof = set()
    todo = [FORMAL / "Poly.lean"]
    while todo:
        path = todo.pop()
        if path in proof:
            continue
        require(path in files, f"Unlisted module: {path}")
        proof.add(path)
        src = path.read_text(encoding="utf-8")
        for name in re.findall(r"^(?:public )?import +((?:Hepta|Poly)\.[\w.]+)", src, re.M):
            d = FORMAL if name.startswith("Poly.") else ROOT / "heptagon5/formal"
            todo.append(d / (name.replace(".", "/") + ".lean"))

    listed = {p for p in files if p.suffix == ".lean"}
    checks = {FORMAL / s for s in ["GoalCheck.lean", "Audit.lean", "compat/Reference.lean"]}
    require(proof | checks == listed, f"Unexpected Lean files: {(proof | checks) ^ listed}")
    unimported = set((FORMAL / "Poly").rglob("*.lean")) - proof
    require(not unimported, f"Unimported proofs: {unimported}")
    print(f"Verified {len(files)} checksums and the import closure of {len(proof)} modules.")
    return files


def run(*args, env=None, quiet=False):
    print("+", " ".join(map(str, args)), flush=True)
    p = subprocess.run(args, cwd=FORMAL, env=env, text=True,
                       stdout=subprocess.PIPE if quiet else None,
                       stderr=subprocess.STDOUT if quiet else None)
    if p.returncode:
        if quiet:
            print(p.stdout)
        raise SystemExit(p.returncode)


def board_tables():
    """Compare the literal inputs. Lean checks the inverse and matching tables."""
    def array(module, name):
        source = (FORMAL / "Poly" / f"{module}.lean").read_text(encoding="utf-8")
        block = source.split(f"def {name} : Array ", 1)[1].split("#[", 1)[1].split("]", 1)[0]
        return " ".join(block.split())

    boards = json.loads((ROOT / "octagon/sector/boards.json").read_text(encoding="utf-8"))
    require([len(b) for b in boards] == [24, 21], "Unexpected board sizes")
    blocks = [f"⟨{flag}, {', '.join(map(str, row))}⟩"
              for flag, b in zip(["false", "true"], boards) for row in b]
    require(", ".join(blocks) == array("BoardsPack", "table"), "boards.json mismatch")
    entries = []
    for line in (ROOT / "triangle_more/result/double/rows.txt").read_text().splitlines():
        y, *cells = line.split()
        entries.extend(f"{cell[0]} {cell[1:]} {y}" for cell in cells)
    require(len(entries) == 188 and ", ".join(entries) == array("TriMacroData", "rows"),
            "rows.txt mismatch")
    print("Matched the 24 + 21 board entries and the 188 order-48 entries.")


def certificates():
    board_tables()
    for script in ["coordinate_certificate", "sixty_certificate", "octagon_certificate"]:
        run(sys.executable, "-B", f"tools/{script}.py", "--check")


def examples(env):
    n = 0
    pattern = re.compile(r"^(~~~|`{3})lean\n(.*?)^\1$", re.S | re.M)
    with tempfile.TemporaryDirectory() as out:
        for file in sorted(FORMAL.glob("*.md")):
            for i, match in enumerate(pattern.finditer(file.read_text(encoding="utf-8")), 1):
                source = Path(out) / f"{file.stem}_{i}.lean"
                source.write_text(match.group(2), encoding="utf-8")
                run("lean", "-j1", "-DwarningAsError=true", source, env=env, quiet=True)
                n += 1
    require(n, "No examples found")
    print(f"Verified {n} Lean examples from the notes.")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true",
                        help="also replay Poly with all imports in a fresh Lean kernel")
    parser.add_argument("--examples", action="store_true",
                        help="check every Lean snippet in the notes separately")
    parser.add_argument("--data-only", action="store_true",
                        help="check hashes, imports and generators without running Lean")
    parser.add_argument("--reference", type=Path,
                        help="path to a separately built dtq1997/polygon-dissection checkout")
    args = parser.parse_args()
    if args.data_only and (args.fresh or args.examples or args.reference):
        parser.error("--data-only cannot be combined with Lean checks")
    start = time.monotonic()
    sources()
    certificates()
    if not args.data_only:
        run("lean", "--version")
        run("lake", "build", "+Poly:olean")
        path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                       cwd=FORMAL, text=True).strip()
        env = dict(os.environ, LEAN_PATH=path)
        for file in ["Audit.lean", "GoalCheck.lean"]:
            run("lean", "-DwarningAsError=true", file, env=env)
        if args.examples:
            examples(env)
        if args.reference:
            lib = args.reference.resolve() / ".lake/build/lib/lean"
            require(lib.is_dir(), f"Missing external build: {lib}")
            ref_env = dict(env, LEAN_PATH=path + os.pathsep + str(lib))
            run("lean", "-DwarningAsError=true", "compat/Reference.lean", env=ref_env)
        if args.fresh:
            run("leanchecker", "--fresh", "--verbose", "Poly", env=env)
    print(f"All requested checks passed in {time.monotonic() - start:.1f} s.")


if __name__ == "__main__":
    main()
