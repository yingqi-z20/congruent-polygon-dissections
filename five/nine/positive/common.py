"""Look for a finite subset of Z[r] that supports a complete three-layer
cover on every point. A search restriction, not a proof about general
polygonal solutions.
"""

from itertools import product, combinations
from multiprocessing import Pool
from pysat.solvers import Solver
from time import monotonic
import json, sys
from blocks import basis


def packet(d, kind):
    # coordinates x+y*w. Allowed elementary increments are
    # (1,0), (0,1), (-1,-1) and the conjugate triple.
    L = range(-d, d + 1)
    if kind == "hex":
        return [(x, y) for x in L for y in L if abs(x - y) <= d]
    if kind == "tri":
        return [(x, y) for x in L for y in L if 0 <= y <= x]
    if kind == "tri2":
        return [(x, y) for x in L for y in L if 0 <= x <= y]
    if kind == "rh":
        return [(x, y) for x in L for y in L if 0 <= x and 0 <= y]
    if kind == "ball":
        return [(x, y) for x in L for y in L if x * x - x * y + y * y <= d * d]
    raise ValueError


def search(case):
    angle, steps, kind, goal, limit = case
    t0 = monotonic()
    source = [basis(k) for k in range(9)]
    target = [
        tuple((-1) ** (angle // 10) * v for v in basis(k - angle // 2))
        for k in range(9)
    ]
    K = 2 * max(steps) + 5

    def pack(P):
        return sum(x * K**j for j, x in enumerate(P))

    dirs = list(map(pack, source + target))
    domain = [
        tuple(k[0] for k in a) + tuple(k[1] for k in a)
        for a in product(*(packet(n, f) for n, f in zip(steps, kind)))
    ]
    idx = {pack(p): i * 25 for i, p in enumerate(domain)}
    assert len(idx) == len(domain)

    def R(x):
        return max(abs(x[i]) for i in range(6))

    def core(x):
        return 0 in x and R(x) <= 1

    S = Solver(name="cd19")

    def eq1(a):
        S.add_clause(a)
        for x, y in combinations(a, 2):
            S.add_clause([-x, -y])

    try:
        if goal == "all":
            if len(domain) % 5:
                return [*case, len(domain), "count"]
        for j, p in enumerate(domain):
            v = pack(p)
            off = j * 25
            occupied = off + 25
            if v == 0 or goal == "all" or (goal == "core" and core(p)):
                S.add_clause([occupied])
            for i in range(3):
                z = off + 19 + i
                y = off + 22 + i
                eq1([-occupied, z, y])
                for k in range(i, 9, 3):
                    a = [-z]
                    for h in (k, k + 9):
                        if v - dirs[h] in idx:
                            a.append(off + h + 1)
                        else:
                            S.add_clause([-off - h - 1])
                    eq1(a)
                for k in ((i + 2) % 3, 9 + (i + 1) % 3):
                    a = [-y]
                    for h in range(k, k + 9, 3):
                        g = idx.get(v + dirs[h])
                        if g is not None:
                            a.append(g + 1 + h)
                    eq1(a)
        S.conf_budget(limit)
        val = S.solve_limited()
        res = [
            *case,
            len(domain),
            val,
            S.accum_stats()["conflicts"],
            round(monotonic() - t0, 3),
        ]
        if val:
            model = set(S.get_model())
            hits = [
                [p, sum(1 << k for k in range(24) if 25 * j + k + 1 in model)]
                for j, p in enumerate(domain)
                if 25 * j + 25 in model
            ]
            assert len(hits) % 5 == 0
            name = "support-%d-%s-%s-%s.json" % (
                angle,
                "-".join(map(str, steps)),
                "-".join(kind),
                goal,
            )
            with open(name, "w") as f:
                json.dump(hits, f)
            res.extend([len(hits), name])
        return res
    finally:
        S.delete()


def tasks(bound, limit):
    for d in range(1, bound + 1):
        for k in ("hex", "tri", "rh", "ball"):
            for sizes in (
                (d, d, d),
                (d, d, max(1, d - 1)),
                (d, max(1, d - 1), max(1, d - 1)),
            ):
                if d == 1 and k == "ball":
                    continue
                if len(packet(d, k)) ** 3 > 100000:
                    continue
                for angle in (240, 110):
                    for goal in ["any", "all", "core"]:
                        yield angle, sizes, (k, k, k), goal, limit
                        if k == "tri":
                            yield angle, sizes, (k, k, "tri2"), goal, limit


if __name__ == "__main__":
    workers, bound, budget = map(int, sys.argv[1:])
    with Pool(workers, maxtasksperchild=5) as pool:
        for row in pool.imap_unordered(
            search, list(dict.fromkeys(tasks(bound, budget)))
        ):
            print(json.dumps(row), flush=True)
