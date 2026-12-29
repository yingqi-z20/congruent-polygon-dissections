"""Compile coaxis.cpp before running. All 2 x 36 five-degree bands."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re, subprocess, sys


def run(case):
    a, k = case
    p = subprocess.run(
        [binary, str(a), "12", str(k)], check=True, capture_output=True, text=True
    )
    s = p.stdout.strip()
    match = re.fullmatch(rf"a={a} k={k} L=12 nodes=(\d+) miss=0 hits=(\d+) ok=(\d+)", s)
    if match is None:
        raise ValueError(s)
    Path(f"part_{a}_{k:02d}.txt").write_text(s + "\n")
    print(s, file=sys.stderr, flush=True)
    return s


if __name__ == "__main__":
    binary = str(Path(sys.argv[1]).resolve())
    with ThreadPoolExecutor(int(sys.argv[2])) as pool:
        for row in pool.map(run, [(a, k) for a in range(2) for k in range(36)]):
            print(row, flush=True)
