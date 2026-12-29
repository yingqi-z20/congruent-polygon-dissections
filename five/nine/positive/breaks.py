"""Continuous one-dimensional periodic rule on an interior sector.
Use variable interval widths in Z[2cos(40 deg)], allowing further cuts
for the incoming choices. Compare all common subintervals.
"""

from itertools import product, combinations
from multiprocessing import Pool
from bisect import bisect_right
from math import gcd
import sys, json, time
from pysat.solvers import Solver

D = 1 << 128


def cubic(x):
    return x**3 - 3 * x * D**2 + D**3


lo, hi = 3 * D // 2, 8 * D // 5
while hi - lo > 1:
    m = (lo + hi) // 2
    if cubic(m) < 0:
        lo = m
    else:
        hi = m
assert cubic(lo) < 0 < cubic(hi)


def add(a, b, k=1):
    return tuple(x + y * k for x, y in zip(a, b))


def mult(a, k):
    return tuple(x * k for x in a)


C = [(2, 0, 0), (0, 1, 0)]
for i in range(8):
    x, y, z = C[-1]
    C.append(add((-z, x + 3 * z, y), C[-2], -1))
assert C.pop() == C[0]


def point(x):
    return x[0] * D * D + x[1] * lo * D + x[2] * lo**2


def shifts(angle, b, j, k, w):
    q = [mult(add(mult(C[i], b), C[(i + j) % 9], k), w) for i in range(9)]
    if angle == 110:
        q.extend([mult(q[l - 1 if l else 8], -1) for l in range(9)])
    else:
        q.extend(q[6:] + q[:6])
    return q


def cuts(n, d):
    return [(a, b, c) for a in range(n) for b, c in product(range(-d, d + 1), repeat=2)]


def normalized(v, n):
    x, y, z = v
    return (x % n, y, z)


def solve(case):
    angle, b, j, k, w, n, d, extra, limit = case
    tic = time.monotonic()
    v = shifts(angle, b, j, k, w)
    N = n * D**2
    Y = sorted(point(p) % N for p in cuts(n, d))
    E = sorted(point(p) % N for p in cuts(n, d + extra))
    A = len(E)
    W = [point(p) % N for p in v]

    def z(t, i):
        return 18 * A + len(Y) * i + bisect_right(Y, t)

    def e(t, k):
        return k * A + bisect_right(E, t)

    S = Solver(name="cd19")

    def one(L):
        S.add_clause(L)
        for a, b in combinations(L, 2):
            S.add_clause([-a, -b])

    try:
        for i in range(3):
            S.add_clause([z(t, i) for t in Y])
            S.add_clause([-z(t, i) for t in Y])
            for t in E:
                for a in range(i, 9, 3):
                    one([-z(t, i), e(t, a), e(t, a + 9)])
            for h in ((i - 1) % 3, 9 + (i + 1) % 3):
                L = range(h, h + 9, 3)
                pts = sorted(set(Y).union(*({(t - W[l]) % N for t in E} for l in L)))
                # All true breakpoints in this common refinement are ordered
                # like their integer approximations. The error in D^2 units
                # is bounded by (abs(y)+4*abs(z))*D for each triple.
                err = (5 * (d + extra) + max(abs(g[1]) + 4 * abs(g[2]) for g in v)) * D
                assert (
                    pts[0] == 0
                    and min(t - u for u, t in zip(pts, pts[1:] + [N])) > 2 * err
                )
                # Check ties of the integer values exactly.
                assert len(pts) == len(
                    set(cuts(n, d)).union(
                        *(
                            {
                                normalized(add(t, v[l], -1), n)
                                for t in cuts(n, d + extra)
                            }
                            for l in L
                        )
                    )
                )
                for t in pts:
                    one([z(t, i)] + [e((t + W[l]) % N, l) for l in L])
        S.conf_budget(limit)
        val = S.solve_limited()
        row = [
            *case,
            len(Y),
            A,
            val,
            S.accum_stats()["conflicts"],
            round(time.monotonic() - tic, 3),
        ]
        if val:
            mask = set(S.get_model())
            data = [
                sum(1 << j for j in range(18) if e(t, j) in mask)
                + sum(1 << (i + 18) for i in range(3) if z(t, i) in mask)
                for t in E
            ]
            row.append(data)
        return row
    finally:
        S.delete()


def cases(size, limit):
    for d in range(1, size + 1):
        for n in [5, 10]:
            for angle in [110, 240]:
                for b, j, k in [
                    (1, 0, 0),
                    (1, 1, -1),
                    (1, 2, -1),
                    (1, 3, -1),
                    (1, 4, -1),
                    (1, 1, 1),
                    (1, 2, 1),
                    (1, 4, 1),
                    (2, 1, -1),
                    (2, 4, 1),
                ]:
                    for w in [1, 2, 3, 4, 6, 7, 8, 9, 11]:
                        if n > 5 and gcd(n, w) > 1:
                            continue
                        for extra in [0, 1]:
                            yield angle, b, j, k, w, n, d, extra, limit


if __name__ == "__main__":
    n, size, L = map(int, sys.argv[1:])
    with Pool(n, maxtasksperchild=12) as pool:
        for rec in pool.imap_unordered(solve, list(cases(size, L)), chunksize=3):
            print(json.dumps(rec), flush=True)
