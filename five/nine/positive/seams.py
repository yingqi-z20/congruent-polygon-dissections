"""Finite breakpoint trials for passing from one colour to the next in
a periodic strip. A SAT model would only describe an interior construction.
"""

from fivecol import tables
from stripes import make_beta, basis, mul, trace
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from bisect import bisect_right
from pysat.solvers import Solver
from multiprocessing import Pool
import sys, json, time

D = 1 << 384
lo, hi = 3 * D // 2, 8 * D // 5


def phi(x):
    return x**3 - 3 * x * D * D + D**3


while hi - lo > 1:
    m = (lo + hi) // 2
    if phi(m) < 0:
        lo = m
    else:
        hi = m
C = [(2, 0, 0), (0, 1, 0)]
for _ in range(7):
    x, y, z = C[-1]
    a, b, c = C[-2]
    C.append((-z - a, x + 3 * z - b, y - c))


@lru_cache(None)
def values(n, w):
    beta = make_beta(n, w)

    def L(j):
        b = mul(beta, basis(j))
        a, x, y = [sum(u * p[j] for p, u in zip(C, b)) for j in range(3)]
        z = (a - trace(b)) * D * D + x * lo * D + y * lo**2
        return z, (abs(x) + 4 * abs(y)) * D

    S = [L(i) for i in range(9)]
    return tuple(x for x, e in S), max(e for x, e in S)


def stage(case):
    t0 = time.monotonic()
    angle, w, m, n, d, scale, limit, idx = case
    u, err = values(n, w)
    v = w + tuple((-x - y) % 5 for x, y in zip(w[:3], w[3:]))
    if angle == 110:
        u = u + tuple(-u[j - 1] for j in range(9))
        v = v + tuple((-v[j - 1]) % 5 for j in range(9))
    else:
        u = u + u[6:] + u[:6]
        v = v + v[6:] + v[:6]
    # Normalized period 5. Both exterior values are fixed.
    a = max(map(abs, u))
    width = (scale * a + 9) // 10
    cuts = {0}
    for _ in range(d):
        cuts.update({p + s * r for p in cuts for r in u for s in [-1, 1]})
    cuts = sorted(p for p in cuts if abs(p) <= width)
    assert width + 4 * a < D * D // 2
    err = (d + 3) * err
    B = len(cuts) + 1
    labels = {}

    def lit(t, h, k):
        j = bisect_right(cuts, t)
        if j == 0 or j == B - 1:
            return 1 if m[(h - (j == 0)) % 5] >> k & 1 else -1
        return 2 + ((h % 5) * 21 + k) * (B - 2) + j - 1

    S = Solver(name="cd19")
    S.add_clause([1])

    def one(L):
        if 1 in L:
            L.remove(1)
            for g in L:
                if g != -1:
                    S.add_clause([-g])
        else:
            L = [g for g in L if g != -1]
            S.add_clause(L)
            for x, y in combinations(L, 2):
                S.add_clause([-x, -y])

    try:
        stop = False
        for i in range(3):
            for t in cuts[:-1]:
                for h in range(5):
                    Z = lit(t, h, 18 + i)
                    for j in range(i, 9, 3):
                        one([-Z, lit(t, h, j), lit(t, h, j + 9)])
            for j in ((i - 1) % 3, 9 + (i + 1) % 3):
                J = range(j, j + 9, 3)
                T = sorted(set(cuts).union(*({p - u[k] for p in cuts} for k in J)))
                assert min(y - x for x, y in zip(T, T[1:])) > 2 * err
                for t in T:
                    for h in range(5):
                        one(
                            [lit(t, h, 18 + i)]
                            + [lit(t + u[k], h + v[k], k) for k in J]
                        )
                    if S.get_status() == False:
                        stop = True
                        break
                if stop:
                    break
            if stop:
                break
        S.conf_budget(limit)
        answer = S.solve_limited()
        reply = [
            angle,
            idx,
            d,
            scale,
            n,
            B,
            S.nof_vars(),
            answer,
            S.accum_stats()["conflicts"],
            round(time.monotonic() - t0, 4),
        ]
        if answer:
            M = set(S.get_model())
            data = []
            for h in range(5):
                data.append(
                    [
                        sum(
                            1 << k
                            for k in range(21)
                            if (lit(t, h, k) in M if lit(t, h, k) > 0 else False)
                        )
                        for t in cuts[:-1]
                    ]
                )
            reply.extend([w, m, data])
        return reply
    finally:
        S.delete()


def cases(n, d, scale, L, count, index):
    for a in [110, 240]:
        P = list(tables(a))
        if index:
            R = set(index[a])
        else:
            R = set(range(len(P)))
        R = sorted(R)
        if count and count < len(R):
            R = R[:: max(1, len(R) // count)][:count]
        for j in R:
            w, m = P[j]
            yield a, w, m, n, d, scale, L, j


if __name__ == "__main__":
    p, n, d, size, limit, count = map(int, sys.argv[1:7])
    ids = None
    if len(sys.argv) > 7:
        ids = {110: [], 240: []}
        for ln in open(sys.argv[7]):
            a, j = map(int, ln.split())
            ids[a].append(j)
    with Pool(p, maxtasksperchild=150) as pool:
        for row in pool.imap_unordered(
            stage, list(cases(n, d, size, limit, count, ids)), chunksize=5
        ):
            print(json.dumps(row), flush=True)
