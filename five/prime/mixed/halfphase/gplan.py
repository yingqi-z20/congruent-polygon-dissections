"""Proposal generator. Integer verification by gamma.cpp is required."""

import os

for key in (
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "BLIS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "NUMEXPR_NUM_THREADS",
):
    os.environ[key] = "1"
from gamma import solve
import numpy as np
from pathlib import Path
import time, sys, multiprocessing


def row(p):
    a, b, z, s, d, mode, k, lo, hi = p
    box = (*((v + 0.5) / d for v in [a, b, z]), 0.5 / d, (lo, hi))
    if mode == 0:
        if a / d > 0.4:
            opt = (
                [(2, 9), (1.5, 9), (3, 10), (1, 10)]
                if s > 0
                else [(1.5, 9), (2, 10), (1, 10), (3, 10)]
            )
        elif z / d > 0.7:
            opt = [(1, 9), (2, 9), (4, 10), (1.5, 10)]
        elif z / d > 0.08:
            opt = [(2, 9), (1, 9), (4, 10), (1.5, 10)]
        else:
            opt = [(1.5, 9), (2, 10), (1, 10), (3, 10)]
        if d >= 512:
            opt += [(2, 14), (1.5, 14)]
        if d >= 1024:
            opt += [(1, 15), (3, 16), (5, 16)]
    elif mode == 1:
        opt = [(2, 17), (1, 15), (3, 17), (4, 17), (1.5, 16), (6, 17), (2, 23)]
    else:
        opt = [
            (i / 2, n)
            for n in [15, 24, 32]
            for i in [4, 2, 3, 6, 8, 10, 13, 16, 1, 5, 7, 12]
        ]
    for t, n in opt:
        m = 512 if n <= 10 else 1024 if n <= 18 else 2048
        w = solve(box, s, t, n, M=m, K=k, loop=7 if mode == 0 else 10)
        if w is not None:
            v = np.rint(10**9 * w).astype(int)
            return [a, b, z, s, d, k, int(t * 4), n, m, lo, hi, *v]
    return [a, b, z, s, lo, hi]


def run(prefix, start, end, workers, out, k=3200):
    path = Path(out)
    path.mkdir(exist_ok=False)
    p = None
    with (path / "proof.txt").open("w") as f, multiprocessing.Pool(workers) as pool:
        d = start
        while d <= end:
            cells = [tuple(map(int, l.split())) for l in open(prefix + str(d))]
            todo = [
                (a, b, z, s, d, 0, k, -134, 134)
                for a, b, z in cells
                for s in (1, -1)
                if p is None or (a // 2, b // 2, z // 2, s) in p
            ]
            t = time.time()
            print(d, len(cells), len(todo), flush=True)
            p = set()
            for i, r in enumerate(pool.imap(row, todo, chunksize=8)):
                if len(r) == 6:
                    p.add(tuple(r[:4]))
                else:
                    print(*r, file=f)
                if (i + 1) % 1024 == 0:
                    print(i + 1, len(p), round(time.time() - t, 1), flush=True)
            f.flush()
            print("left", len(p), round(time.time() - t, 1), flush=True)
            (path / str(d)).write_text(
                "".join(" ".join(map(str, z)) + "\n" for z in sorted(p))
            )
            if not p:
                return
            d *= 2


if __name__ == "__main__":
    run(sys.argv[1], *map(int, sys.argv[2:5]), sys.argv[5])
