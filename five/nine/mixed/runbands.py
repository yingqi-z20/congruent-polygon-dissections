"""Replay all continuous centred cases. Use a directory containing ./continuous."""

import concurrent.futures
from pathlib import Path
import subprocess
import sys
import time


def run(job):
    ty, n = job
    name = f"b{ty}_{n:03d}"
    start = time.monotonic()
    with open(name + ".err", "w") as err:
        r = subprocess.run(
            ["./continuous", str(ty), str(n)],
            capture_output=False,
            stdout=subprocess.PIPE,
            stderr=err,
            text=True,
        )
    Path(name + ".out").write_text(r.stdout)
    print(
        name,
        r.returncode,
        int(time.monotonic() - start),
        r.stdout[-200:].strip(),
        flush=True,
    )
    return r.returncode, r.stdout


def main():
    workers = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    if workers < 1:
        raise ValueError
    jobs = [(i, k) for i in range(3) for k in range(144 if i == 2 else 72)]
    # Order the work so very slow slabs are less likely to arrive last.
    jobs.sort(key=lambda t: (t[1] % 12, t))
    with concurrent.futures.ThreadPoolExecutor(workers) as exe:
        results = dict(zip(jobs, exe.map(run, jobs)))
    if any(r for r, t in results.values()):
        raise SystemExit(1)
    Path("continuous.txt").write_text("".join(results[k][1] for k in sorted(jobs)))


if __name__ == "__main__":
    main()
