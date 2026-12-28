"""Reproduce the heptagon proof build and check the Lean reports.
Run from any directory. Python checks identities and reports, not mathematical truth.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

CHECKPOINT = Path(__file__).resolve().parent
FORMAL = CHECKPOINT.parent / "formal"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
GOAL = "Hepta.not_five"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def sources():
    required = {"Hepta.lean", "Audit.lean", "GoalCheck.lean", "CheckOffset.lean", "lean-toolchain",
                "lakefile.toml", "lake-manifest.json", "LICENSE", "NOTICE"}
    required.update(p.relative_to(FORMAL).as_posix()
                    for p in (FORMAL / "Hepta").rglob("*.lean"))
    seen = set()
    for line in (CHECKPOINT / "sources.sha256").read_text().splitlines():
        digest, name = line.split("  ", 1)
        require(name in required and name not in seen, "Unexpected file " + name)
        data = (FORMAL / name).read_bytes()
        require(hashlib.sha256(data).hexdigest() == digest, "SHA-256 mismatch for " + name)
        seen.add(name)
    require(seen == required, "Missing entries " + repr(sorted(required - seen)[:10]))
    print("SHA-256 matched", len(seen), "files", flush=True)


def read_reports(text):
    result = {}
    for m in re.finditer(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
                         text, re.MULTILINE):
        name = m.group(1)
        require(name not in result, "Duplicate axiom report " + name)
        ax = {s.strip() for s in (m.group(2) or "").split(",") if s.strip()}
        require(ax <= STANDARD, "Unexpected axiom for " + name + " " + repr(ax - STANDARD))
        result[name] = ax
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sources-only", action="store_true", help="just compare the source files")
    p.add_argument("--no-build", action="store_true", help="require up-to-date Lake products")
    p.add_argument("--rehash", action="store_true", help="also request Lake --rehash")
    p.add_argument("--trace", action="store_true", help="also walk actual type and proof terms")
    args = p.parse_args()
    if args.sources_only and (args.trace or args.no_build or args.rehash):
        p.error("--sources-only cannot be combined with a Lean check")
    sources()
    if args.sources_only:
        return
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "1")
    def run(*cmd, capture=False):
        print("+", *cmd, flush=True)
        out = subprocess.run(cmd, cwd=FORMAL, env=env, check=True, text=True,
                             stdout=subprocess.PIPE if capture else None)
        return out.stdout

    run("lake", "env", "lean", "--version")
    opts = [arg for arg, use in [("--no-build", args.no_build),
                                  ("--rehash", args.rehash)] if use]
    run("lake", *opts, "build", "Hepta")
    text = run("lake", "env", "lean", "GoalCheck.lean", capture=True)
    print(text, end="", flush=True)
    checked = read_reports(text)
    require(GOAL in checked, "Missing goal axiom report")
    names = re.findall(r"^#print axioms (\S+)$", (FORMAL / "Audit.lean").read_text(), re.MULTILINE)
    require(len(set(names)) == len(names) and GOAL in names, "Incomplete audit file")
    audit = run("lake", "env", "lean", "Audit.lean", capture=True)
    results = read_reports(audit)
    if list(results) != names:
        print(audit, file=sys.stderr)
        raise SystemExit("Unexpected number, names, or order of declarations")
    require(results[GOAL] == checked[GOAL], "Inconsistent goal reports")
    print("Verified", len(names), "axiom reports. No axioms for",
          sum(not a for a in results.values()), "declarations.")
    print(GOAL, "depends on", sorted(results[GOAL]), flush=True)
    if args.trace:
        run("lake", "env", "lean", "--run", "../checkpoint/TraceProof.lean")


if __name__ == "__main__":
    main()
