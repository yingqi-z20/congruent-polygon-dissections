"""Inspect proposed Y from sampled lattice cosets.
A failed coset count invalidates that proposal only.
"""

from match import Candidate, params0, polygon, w
import json, sys
import numpy as np
from multiprocessing import Pool


def probe(item):
    d, n = item
    i, k = d["i"], d["k"]
    data = np.load(d["path"])
    a = Candidate(params0[i], k)
    rng = np.random.default_rng(910007 + i)
    try:
        a.table = {key.tobytes(): int(v) for key, v in zip(data["keys"], data["mask"])}
        ntrained = len(a.table)
        # The other keys were never selected. Fill them by zero.
        a.fresh = lambda: 0
        for step in range(n):
            z = ((rng.random() - 0.5) + (rng.random() - 0.5) * w) * a.L
            x = z + a.points
            u = a.index(x / a.u).sum() + a.index(a.u * (x + a.D)).sum()
            v = 0
            for j in range(3):
                y = x * (w**j) + a.t
                y = y[polygon(y, a.c)]
                v += len(y) - a.index(y).sum()
            if u != v:
                return i, k, step, int(u), int(v), len(a.table) - ntrained
        return i, k, n, 0, 0, len(a.table) - ntrained
    finally:
        a.sol.delete()


if __name__ == "__main__":
    tasks = [
        (r, 400) for r in map(json.loads, open(sys.argv[2])) if r["status"] is True
    ]
    with Pool(int(sys.argv[1])) as p:
        for row in p.imap_unordered(probe, tasks, chunksize=4):
            print(*row, flush=True)
