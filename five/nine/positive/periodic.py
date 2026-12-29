"""Seek a periodic background on Z[r] that allows a single finite trade.
A torus assignment alone is never a dissection.
"""

from cube import window
from random import Random
from itertools import product, combinations
from functools import lru_cache
import json, sys, time
from multiprocessing import Pool
from pysat.solvers import Solver


def unpack(p):
    a = []
    for i in range(6):
        h = (p + 50) % 101 - 50
        p = (p - h) // 101
        a.append(h)
    assert p == 0
    return a


@lru_cache(maxsize=32)
def cached(angle, rot, d):
    return window(angle, rot, d, 0)


def solve(case):
    angle, rot, d, group, vectors, j, lim = case
    t = time.monotonic()
    dirs, ch, act, inner = cached(angle, tuple(rot), d)

    @lru_cache(None)
    def point(p):
        x = unpack(p)
        return tuple(
            sum(a * b for a, b in zip(x, v)) % n for n, v in zip(group, vectors)
        )

    def move(p, j):
        return tuple((a + b) % n for a, b, n in zip(p, point(dirs[j]), group))

    if {point(p) for p in ch if ch[p] == 1} & {point(p) for p in ch if ch[p] == -1}:
        return [*case, 0, "repeat"]
    ids = {}

    def val(p, j):
        return ids.setdefault((p, j), len(ids) + 1)

    def E(p, j):
        return val(p if (p, j) in act else point(p), j)

    def one(L):
        S.add_clause(L)
        for a, b in combinations(L, 2):
            S.add_clause([-a, -b])

    cells = list(product(*(range(n) for n in group)))
    S = Solver(name="cd19")
    try:
        for p, c in ch.items():
            S.add_clause([c * val(point(p), 18)])
        for p in cells:
            for i in range(3):
                z = val(p, 18 + i)
                for k in range(i, 9, 3):
                    one([-z, val(p, k), val(p, k + 9)])
                for h in ((i - 1) % 3, 9 + (i + 1) % 3):
                    one([z] + [val(move(p, j), j) for j in range(h, h + 9, 3)])
        for p, i in sorted(inner):
            z = val(point(p), 18 + i)
            if i == 0 and p in ch:
                z = -z
            for k in range(i, 9, 3):
                if z < 0 or (p, k) in act or (p, k + 9) in act:
                    one([-z, E(p, k), E(p, k + 9)])
            for h in ((i - 1) % 3, 9 + (i + 1) % 3):
                L = [(p + dirs[j], j) for j in range(h, h + 9, 3)]
                if z < 0 or any(u in act for u in L):
                    one([z] + [E(q, k) for q, k in L])
        S.conf_budget(lim)
        ok = S.solve_limited()
        ans = [
            *case,
            len(ids),
            ok,
            S.accum_stats()["conflicts"],
            round(time.monotonic() - t, 3),
        ]
        if ok:
            m = set(S.get_model())
            changed = [
                (unpack(p), k)
                for p, k in sorted(act)
                if (E(p, k) in m) != (val(point(p), k) in m)
            ]
            masks = [sum(1 << h for h in range(21) if val(p, h) in m) for p in cells]
            ans.extend([len(changed), masks, changed])
        return ans
    finally:
        S.delete()


def tasks(n, L):
    for k, group in enumerate(
        (
            (5, 5, 5),
            (5, 5),
            (5, 10),
            (25,),
            (35,),
            (50,),
            (65,),
            (75,),
            (105,),
            (155,),
            (5, 5, 2),
            (5, 5, 3),
            (5, 4, 4),
            (5, 3, 3, 3),
        )
    ):
        rng = Random(8967432 + k)
        for j in range(n):
            for angle in (240, 110):
                if k == 0 and j % 3 == 0:
                    V = [
                        [rng.randrange(1, 5) if m % 3 == i else 0 for m in range(6)]
                        for i in range(3)
                    ]
                else:
                    V = [[rng.randrange(n0) for u in range(6)] for n0 in group]
                    if j % 2 == 0:
                        W = [0, 0, 0, 1, 3, 1] if angle == 110 else [0, 0, 0, 1, 1, 1]
                        V[0] = [x + 5 * (y // 5) for x, y in zip(W, V[0])]
                rot = (
                    (0, 0, 0)
                    if angle == 240
                    else (0, rng.randrange(3), rng.randrange(3))
                )
                yield angle, rot, (3 if angle == 240 else 5) + j % 2, group, V, j, L


if __name__ == "__main__":
    p, n, L = map(int, sys.argv[1:])
    with Pool(p, maxtasksperchild=40) as pool:
        for x in pool.imap_unordered(solve, list(tasks(n, L)), chunksize=3):
            print(json.dumps(x), flush=True)
