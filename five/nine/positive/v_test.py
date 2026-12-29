"""Fresh tests independent of SAT samples. Unlisted cells of a proposal are
set to zero. A conflict using only listed cells is recorded separately.
"""

from multiprocessing import Pool
import json, sys
import numpy as np
from cells import Trial, seeds, w
from match import Candidate, polygon
from v_search import line_levels, gen

data = gen(2, 2)


def candidate(j, k, mode):
    p = data[j][0]
    q = (Candidate if mode else Trial)(p, 0 if k >= 16 else k)
    if k >= 16:
        q.cell = q.levels = line_levels(p, q, k)
    return q


def ytest(a, rng, d, n):
    a.table = {key.tobytes(): int(v) for key, v in zip(d["keys"], d["mask"])}
    a.fresh = lambda: -1
    empty = 0
    first = None
    for s in range(n):
        z = ((rng.random() - 0.5) + (rng.random() - 0.5) * w) * a.L
        x = z + a.points
        arr = [a.index(x / a.u), a.index(a.u * (x + a.D))]
        target = 0
        for k in range(3):
            y = x * w**k + a.t
            h = y[polygon(y, a.c)]
            arr.append(a.index(h))
            target += len(h)
        all0 = np.concatenate(arr)
        covered = int((all0 == 1).sum())
        missing = int((all0 < 0).sum())
        if covered != target:
            if first is None:
                first = [s, covered, target, missing]
            empty += 1
        if covered > target or covered + missing < target:
            return [first, s, covered, target, missing, empty]
    return [first, None, n, empty]


def qtest(a, rng, d, n):
    a.box = {v.tobytes(): i + 1 for i, v in enumerate(d["keys"])}
    a.reps = [0] * len(a.box)
    z = seeds(rng, n)
    x = z - a.c
    x[::2] = x[::2].conj()
    idx = a.index(
        np.concatenate([x, x * w, x * w**2, (x - a.t) / a.u, (x.conj() - a.t) / a.u])
    ).reshape(5, -1)
    mask = np.r_[False, d["mask"]]
    new = (idx >= len(mask)).sum(axis=0)
    cover = np.r_[mask, np.zeros(len(a.box) + 1 - len(mask), dtype=bool)][idx].sum(
        axis=0
    )
    strong = int(((cover > 1) | (cover + new < 1)).sum())
    return [np.bincount(cover, minlength=6).tolist(), strong]


def one(row):
    j, k, m = row[:3]
    q = candidate(j, k, m)
    name = ("mat" if m else "cell") + f"-{j}-{k}.npz"
    rng = np.random.default_rng(13039771 + 101 * j + 17 * k + m)
    try:
        with np.load(name) as d:
            assert np.allclose(d["levels"], q.cell if m else q.levels)
            result = ytest(q, rng, d, 140) if m else qtest(q, rng, d, 32768)
            return [j, k, m, *result]
    finally:
        q.sol.delete()


if __name__ == "__main__":
    tasks = [row for row in map(json.loads, open(sys.argv[2])) if row[-2] is True]
    with Pool(int(sys.argv[1]), maxtasksperchild=40) as pool:
        for row in pool.imap_unordered(one, tasks):
            print(json.dumps(row), flush=True)
