"""Search for two exact patterns agreeing outside a finite interior window.
Free exterior, so a hit verifies two completions only on the window itself.
The disk and all shifts use integral coordinates in the cyclotomic basis.
"""

from itertools import combinations
from time import monotonic
from multiprocessing import Pool
from flips import region
from blocks import basis
from pysat.solvers import Solver
import json, sys


def work(case):
    angle, R, limit, seed = case
    t = monotonic()
    V = list(region(R))
    B = 2 * R + 5

    def pack(v):
        return sum(a * B**j for j, a in enumerate(v))

    idx = {pack(v): 42 * j + 1 for j, v in enumerate(V)}
    assert len(idx) == len(V)
    ds = list(map(pack, map(basis, range(9))))
    ds = ds + ([-ds[k - 1] for k in range(9)] if angle == 110 else ds[6:] + ds[:6])
    ext = {}

    def bit(p, j, s):
        if p not in idx:
            return ext.setdefault((p, j), 42 * len(V) + 1 + len(ext))
        return idx[p] + s * 21 + j

    S = Solver(name="cd19")

    def same(a, b):
        S.add_clause([a, -b])
        S.add_clause([-a, b])

    def one(L):
        S.add_clause(L)
        for a, b in combinations(L, 2):
            S.add_clause([-a, -b])

    try:
        S.add_clause([bit(0, 18, 0)])
        S.add_clause([-bit(0, 18, 1)])
        for s in range(2):
            for p in idx:
                for i in range(3):
                    z = bit(p, 18 + i, s)
                    for j in range(i, 9, 3):
                        one([-z, bit(p, j, s), bit(p, j + 9, s)])
                        for k in (j, j + 9):
                            if s and p - ds[k] not in idx:
                                same(bit(p, k, 0), bit(p, k, 1))
                    for j in ((i - 1) % 3, 9 + (i + 1) % 3):
                        one([z] + [bit(p + ds[k], k, s) for k in range(j, j + 9, 3)])
        if seed == 1:
            # only allow the central layer-0 target to receive all three
            # of its incoming assignments from the same type of source
            same(bit(0, 0, 0), bit(0, 3, 0))
            same(bit(0, 0, 0), bit(0, 6, 0))
        if seed == 2:
            S.add_clause([bit(0, 0, 0)])
            S.add_clause([bit(0, 12, 0)])
        S.conf_budget(limit)
        ok = S.solve_limited()
        ans = [
            *case,
            len(idx),
            ok,
            S.accum_stats()["conflicts"],
            round(monotonic() - t, 3),
        ]
        if ok:
            M = set(S.get_model())

            def masks(p):
                return [
                    sum(1 << j for j in range(21) if bit(p, j, s) in M)
                    for s in range(2)
                ]

            C = [(v, *masks(p)) for p, v in zip(idx, V)]
            C = [(v, a, b) for v, a, b in C if a != b]
            printname = "trade-%d-%d-%d.json" % (angle, R, seed)
            with open(printname, "w") as f:
                json.dump(C, f)
            ans.extend(
                [len(C), sum((a >> 18) != (b >> 18) for v, a, b in C), printname]
            )
        return ans
    finally:
        S.delete()


if __name__ == "__main__":
    p, n, L = map(int, sys.argv[1:])
    with Pool(p, maxtasksperchild=1) as pool:
        for x in pool.imap_unordered(
            work,
            [
                (a, d, L, s)
                for d in range(1, n + 1)
                for a in (110, 240)
                for s in range(3)
            ],
        ):
            print(json.dumps(x), flush=True)
