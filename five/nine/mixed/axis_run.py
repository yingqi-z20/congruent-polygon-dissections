"""Enumerate disjoint angular intervals with both local options allowed."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys
import time


def run(i):
    start = time.monotonic()
    name = f"a{i:03d}"
    with open(name + ".err", "w") as err:
        p = subprocess.run(
            ["./axis_all", "2", "5", str(i)],
            stdout=subprocess.PIPE,
            stderr=err,
            text=True,
        )
    Path(name + ".out").write_text(p.stdout)
    print(
        name, p.returncode, int(time.monotonic() - start), p.stdout.strip(), flush=True
    )
    return p.returncode, p.stdout


if __name__ == "__main__":
    jobs = sorted(range(144), key=lambda i: (min((i % 16), 15 - (i % 16)), i))
    with ThreadPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 1) as exe:
        results = dict(zip(jobs, exe.map(run, jobs)))
    if any(r for r, s in results.values()):
        raise SystemExit(1)
    Path("axis_all.txt").write_text("".join(results[k][1] for k in sorted(jobs)))
