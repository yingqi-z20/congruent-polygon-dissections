"""Search for a local replacement with the same exterior assignment.
Distance is in the incidence graph on (position,layer) pairs. One
site at the centre must switch between receiving and sending.
"""

from itertools import combinations
from multiprocessing import Pool
from time import monotonic
from blocks import basis
from pysat.solvers import Solver
import sys, json


def walk(angle, L):
    def pack(v):
        return sum(a * 101**j for j, a in enumerate(v))

    W = list(map(pack, map(basis, range(9))))
    d = W + ([-W[j - 1] for j in range(9)] if angle == 110 else W[6:] + W[:6])

    def groups(p, i):
        for j in range(i, 9, 3):
            yield [
                (p, j, (p - d[j], (i + 1) % 3)),
                (p, j + 9, (p - d[j + 9], (i - 1) % 3)),
            ]
        for l in [(i - 1) % 3, (i + 1) % 3 + 9]:
            yield [(p + d[j], j, (p + d[j], j % 3)) for j in range(l, l + 9, 3)]

    layer = {(0, 0): 0}
    side = [(0, 0)]
    for distance in range(1, L + 1):
        new = []
        for p, i in side:
            for row in groups(p, i):
                for v, j, site in row:
                    if site not in layer:
                        layer[site] = distance
                        new.append(site)
        side = new
    return layer, groups


def unpack(p):
    a = []
    for j in range(6):
        b = (p + 50) % 101 - 50
        a.append(b)
        p = (p - b) // 101
    assert p == 0
    return a


def work(case):
    angle, R, near, mode, solver, limit = case
    start = monotonic()
    S = Solver(name=solver)
    ids = {}
    sites, groups = walk(angle, R + near)

    def var(p, j, t):
        return ids.setdefault((p, j, t), len(ids) + 1)

    def same(a, b):
        S.add_clause([a, -b])
        S.add_clause([-a, b])

    def one(L):
        S.add_clause(L)
        for a, b in combinations(L, 2):
            S.add_clause([-a, -b])

    def Z(p, i, t):
        return var(p, 18 + i, t if sites[p, i] <= R else 0)

    try:
        S.add_clause([Z(0, 0, 0)])
        S.add_clause([-Z(0, 0, 1)])
        same_id = {}
        for (p, i), dist in sites.items():
            for h, L in enumerate(groups(p, i)):
                inside = dist <= R
                for t in range(1 + int(inside)):
                    v = Z(p, i, t)
                    row = [v if h >= 3 else -v]
                    for q, j, nb in L:
                        u = t if inside and sites.get(nb, R + 1) <= R else 0
                        row.append(var(q, j, u))
                    one(row)
                if mode >= 3 and inside:
                    a = Z(p, i, 0)
                    b = Z(p, i, 1)
                    for q, j, nb in L:
                        if sites.get(nb, R + 1) > R:
                            continue
                        x, y = var(q, j, 0), var(q, j, 1)
                        # An assignment can change only where its two
                        # endpoints are not simultaneously fixed in the
                        # state forbidding this edge. Also, a change of
                        # the centre state forces a change in this group.
                        if (q, j) not in same_id:
                            h0 = var(q, j + 40, 0)
                            same_id[q, j] = h0
                            S.add_clause([x, y, -h0])
                            S.add_clause([-x, -y, -h0])
                            S.add_clause([-x, y, h0])
                            S.add_clause([x, -y, h0])
                    v = [same_id[q, j] for q, j, nb in L if sites.get(nb, R + 1) <= R]
                    S.add_clause([a, -b] + v)
                    S.add_clause([-a, b] + v)
        if same_id:
            S.set_phases([-i for i in same_id.values()])
        if mode % 3 == 1:
            for i in (3, 6):
                same(var(0, 0, 0), var(0, i, 0))
        if mode % 3 == 2:
            S.add_clause([var(0, 0, 0)])
            S.add_clause([var(0, 12, 0)])
        S.conf_budget(limit)
        val = S.solve_limited()
        row = [
            *case,
            len(sites),
            len(ids),
            val,
            S.accum_stats()["conflicts"],
            round(monotonic() - start, 3),
        ]
        if val:
            model = set(S.get_model())
            changes = []
            for (p, j, s), idx in ids.items():
                if s and (idx in model) != (ids[p, j, 0] in model):
                    changes.append((unpack(p), j, int(idx in model)))
            name = "flip-%d-%d-%d-%d-%s.json" % (angle, R, near, mode, solver)
            with open(name, "w") as f:
                json.dump(changes, f)
            row.extend([name, len(changes), sum(j >= 18 for v, j, t in changes)])
        return row
    finally:
        S.delete()


if __name__ == "__main__":
    workers, lo, hi, near, limit = map(int, sys.argv[1:6])
    angles = tuple(map(int, sys.argv[6].split(",")))
    solvers = sys.argv[7:] or ["cd19"]
    with Pool(workers, maxtasksperchild=3) as pool:
        for row in pool.imap_unordered(
            work,
            [
                (a, d, near, k, s, limit)
                for d in range(lo, hi + 1)
                for s in solvers
                for k in (0, 3)
                for a in angles
            ],
        ):
            print(json.dumps(row), flush=True)
