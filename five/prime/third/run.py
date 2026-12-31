"""Run the threefold limiting inequalities in two scale regimes."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
import os
import re
import subprocess as sp
import sys

from derive import HERE, create


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--parts", type=int, default=8)
    parser.add_argument("--den", type=int, default=512)
    parser.add_argument("--cap", type=int, default=5)
    parser.add_argument("--ratio", type=int, choices=(4, 5, 6), default=4)
    parser.add_argument("--fast", action="store_true")
    parser.add_argument("--cxx", default=os.environ.get("CXX", "c++"))
    a = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Assertions required")
    d = a.out.resolve()
    if a.ratio in (5, 6):
        for check in ("check_sector.py", "check_cross.py"):
            flags = ["--sixth"] if a.ratio == 6 and check == "check_sector.py" else []
            sp.run([sys.executable, "-B", HERE / check, *flags], check=True)
    d.mkdir(parents=True, exist_ok=False)
    create(d)
    exe = d / "limit"
    flags = [
        "-std=c++17",
        "-O3",
        "-ffp-contract=off",
        "-Wall",
        "-Wextra",
        "-D_GLIBCXX_ASSERTIONS",
    ]
    if not a.fast:
        flags += ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
    sp.run([a.cxx, *flags, "-I", d, HERE / "limit.cpp", "-o", exe], check=True)
    m = a.parts
    if not (0 < m <= 2**23 and not m & (m - 1) and 1 <= a.den <= 2**23):
        raise ValueError("invalid partition")
    todo = [(slow, j) for slow in (0, 1) for j in range(m)]

    def work(key):
        slow, j = key
        z = sp.run(
            [exe, *map(str, (slow, a.ratio, a.den, a.cap, m, j))],
            text=True,
            capture_output=True,
        )
        (d / f"{slow}-{j}.log").write_text(z.stderr)
        if z.returncode or z.stdout:
            (d / f"{slow}-{j}.open").write_text(z.stdout)
            raise ValueError(key, z.stderr[-300:])
        pattern = rf"slow {slow} ratio 1/{a.ratio} band {j}/{m} target {2**23 // a.den} cap {a.cap} leaves ([1-9]\d*) domain (\d+) made (\d+) trials (\d+) maxdepth (\d+) open 0 time \d+\.\d+"
        r = re.fullmatch(pattern, z.stderr.rstrip("\n"))
        if not r:
            raise ValueError(key, z.stderr[-300:])
        n, dom, built, trials, depth = map(int, r.groups())
        if not (0 <= dom <= n and 0 <= built <= trials and 0 <= depth <= a.cap):
            raise ValueError(key)
        return n, dom, built, trials, depth

    rows = {}
    with ThreadPoolExecutor(a.jobs) as pool:
        jobs = {pool.submit(work, t): t for t in todo}
        for f in as_completed(jobs):
            rows[jobs[f]] = f.result()
            print("passed", jobs[f], flush=True)
    with (d / "summary.txt").open("w") as out:
        for slow, j in todo:
            out.write((d / f"{slow}-{j}.log").read_text())
        for slow in (0, 1):
            values = [rows[slow, j] for j in range(m)]
            msg = (
                "regime %d bands %d leaves %d domain %d made %d trials %d maxdepth %d open 0"
                % (
                    slow,
                    m,
                    *[sum(q[i] for q in values) for i in range(4)],
                    max(q[4] for q in values),
                )
            )
            print(msg)
            print(msg, file=out)


if __name__ == "__main__":
    main()
