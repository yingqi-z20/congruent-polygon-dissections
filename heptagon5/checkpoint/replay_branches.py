"""Optional additional replay. From formal/ after building Hepta.

   LEAN_NUM_THREADS=1 lake env python3 ../checkpoint/replay_branches.py --jobs 1

Each branch is checked from empty including its imports. Then DualAll is
replayed over its imports. This differs from a single leanchecker --fresh Hepta.
"""
from pathlib import Path
import argparse
import concurrent.futures
import datetime
import os
import subprocess
import sys
import time

BASE = "Hepta.OffGoal"
SECTORS = {str(s): "Hepta.Dual%02dJoin" % s for s in range(22)}
TOP = "Hepta.DualAll"


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds")


def run(name, fresh, folder):
    cmd = ["leanchecker", "-v"] + (["--fresh"] if fresh else []) + [name]
    print(now(), "begin", name, flush=True)
    start = time.monotonic()
    with (folder / (name + ".log")).open("w") as out:
        print(now(), *cmd, file=out, flush=True)
        p = subprocess.run(cmd, env=dict(os.environ, LEAN_NUM_THREADS="1"),
                           stdout=out, stderr=subprocess.STDOUT)
        result = now(), "end", name, "seconds", round(time.monotonic() - start, 2), "exit", p.returncode
        print(*result, file=out, flush=True)
        print(*result, flush=True)
    return p.returncode == 0


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--logs", type=Path, default=Path("replay-logs"))
    p.add_argument("parts", nargs="*", help="sector numbers 0 to 21, base, top. Default is all")
    args = p.parse_args()
    if any(x not in SECTORS and x not in {"base", "top"} for x in args.parts):
        p.error("use a sector number from 0 to 21, base, or top")
    if args.jobs < 1:
        p.error("jobs must be positive")
    args.logs.mkdir(parents=True, exist_ok=True)
    wanted = list(dict.fromkeys(args.parts or ["base", *SECTORS, "top"]))
    branches = [BASE if x == "base" else SECTORS[x] for x in wanted if x != "top"]
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        outcomes = list(pool.map(lambda n: run(n, True, args.logs), branches))
    if not all(outcomes):
        sys.exit(1)
    if "top" in wanted and not run(TOP, False, args.logs):
        sys.exit(1)
    print(now(), "successful", len(wanted), flush=True)


if __name__ == "__main__":
    main()
