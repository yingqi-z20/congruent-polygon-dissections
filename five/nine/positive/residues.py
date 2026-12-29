"""Search W- and S-symmetric Y on the full finite module Z[r]/(5).
These colours are a potential periodic interior rule, not a dissection.
Variables F,G are independent orientations of the same three-point orbits.
"""

import sys, json
from itertools import combinations, product
from multiprocessing import Pool
from time import monotonic
from pysat.solvers import Solver
from blocks import basis


def add(p, q):
    return tuple((x + y) % 5 for x, y in zip(p, q))


def rn(p, k):
    v = p + (0, 0, 0)
    return tuple((v[(i - k) % 9] - v[(6 + i % 3 - k) % 9]) % 5 for i in range(6))


def conj(p):
    v = p + (0, 0, 0)
    return tuple((v[-i % 9] - v[(-6 - i % 3) % 9]) % 5 for i in range(6))


def neg(p):
    return tuple((-x) % 5 for x in p)


def test(args):
    a, extra, name, limit = args
    tick = monotonic()
    r = basis(1)
    o = basis(0)
    t = add(r, neg(o)) if a == 110 else tuple(x % 5 for x in basis(6))
    U = neg(t)
    B = neg(conj(t))
    V = list(product(range(5), repeat=6))
    assert all(
        rn(rn(x, 4), 5) == x
        and conj(conj(x)) == x
        and rn(conj(x), 1) == conj(rn(x, -1))
        for x in V
    )
    S = Solver(name=name)
    ids = {}

    def index(p):
        return ids.setdefault(p, len(ids) + 1)

    def slot(p, b):
        if b == 0:
            orbit = [rn(v, k) for v in (p, conj(p)) for k in range(0, 9, 3)]
            if extra:
                orbit.extend([neg(v) for v in list(orbit)])
            p = min(orbit)
        return index((p, b))

    def exactly(arr):
        S.add_clause(arr)
        for x, y in combinations(arr, 2):
            S.add_clause([-x, -y])

    for p in V:
        z = slot(p, 0)
        if p <= rn(p, 3) and p <= rn(p, 6):
            for b in (1, 2):
                exactly([z] + [slot(rn(p, k), b) for k in (0, 3, 6)])
        exactly([-z, slot(rn(add(p, U), -1), 1), slot(rn(add(p, B), 1), 2)])
    S.conf_budget(limit)
    val = S.solve_limited()
    row = [
        *args,
        len(ids),
        val,
        S.accum_stats()["conflicts"],
        round(monotonic() - tick, 3),
    ]
    if val:
        model = set(S.get_model())
        hits = [sum((1 << s) for s in range(3) if slot(p, s) in model) for p in V]
        assert sum(h & 1 for h in hits) == len(hits) * 2 // 5
        path = "tor-%d-%d-%s.json" % (a, extra, name)
        with open(path, "w") as f:
            json.dump(hits, f)
        row.append(path)
    S.delete()
    return row


if __name__ == "__main__":
    workers, lim = map(int, sys.argv[1:3])
    work = list(product((110, 240), (1, 0), sys.argv[3:], [lim]))
    with Pool(workers, maxtasksperchild=1) as p:
        for row in p.imap_unordered(test, work):
            print(json.dumps(row), flush=True)
