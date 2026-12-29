"""Order-36 orbit incidence experiments. Exact point identities via Z[zeta_36],
floating containment tests. No exact acceptance from truncation.
"""

from math import pi
from cmath import exp
from random import Random
from itertools import combinations
from multiprocessing import Pool
from time import monotonic
import json, sys
from pysat.solvers import Solver
from m36 import choices, H
from functools import lru_cache

z = exp(1j * pi / 18)


@lru_cache(None)
def vec(i):
    if i >= 36 or i < 0:
        return vec(i % 36)
    if i < 12:
        return tuple(int(j == i) for j in range(12))
    return tuple(a - b for a, b in zip(vec(i - 6), vec(i - 12)))


def terms(j):
    if j <= 4 or j in (7, 8):
        jump = [0, 2, -2, 4, -4, None, None, 1, -1][j]
        return [(0, 1)], [(18 + jump, 1)]
    if j in (5, 6):
        # 2 i sqrt(3) t / y = +/- (z^2-z^-2)-2 sqrt(3)
        sign = 1 if j == 5 else -1
        A = [(2, sign), (-2, -sign)]
        B = [(3, -2), (-3, -2)]
        return A + B, A + [(i, -b) for i, b in B]
    q = [2, -2, 3, -3, 1, -1][j - 9]
    return [(0, q), (9, 10)], [(0, q), (9, -10)]


def translations(j, deg, t, depth):
    d = deg // 10
    A, B = terms(j)

    def value(v):
        return sum(z**i * b for i, b in v)

    assert abs(value(A) / value(B) - t / t.conjugate()) < 1.0e-9
    layer = []
    base = 256 * (depth + 3)
    pe = [base**i for i in range(12)]
    for i in range(12):
        for f, items in enumerate([A, B]):
            for k in range(3):
                r = d * i + 12 * k
                shift = sum(
                    b * sum(a * g for a, g in zip(vec(r + l), pe)) for l, b in items
                )
                step = z ** (r % 36) * (t if not f else t.conjugate())
                layer.append((shift, step))
    return layer


def run(case):
    seq, par, trial, depth, limit, cap = case
    tick = monotonic()
    deg, o, s, j, x, y = par
    t = complex(x, y)
    rng = Random(17891 * seq + 499843 * trial + 72131)
    if trial == 0:
        p0 = 1 - 1.0e-7 + 2.9e-8j
    elif trial == 1:
        p0 = (1 + z**4) * 0.5 * (1 + 1.0e-7)
    elif trial == 2:
        p0 = 1.0e-6 * (1 + 0.121j)
    elif trial % 2:
        p0 = (1 + (z**4 - 1) * rng.random()) * (1 - abs(t) * rng.random() ** 3)
    else:
        p0 = exp(2j * pi * rng.random()) * rng.random()
    shift = translations(j, deg, t, depth)
    support = [
        [-(z ** ((4 * h - i * (deg // 10)) % 36)) for h in range(9)] for i in range(4)
    ]
    pos = {0: p0}
    inside = {}

    def has(p, i):
        a = i % 4
        if (p, a) not in inside:
            u = pos[p]
            inside[p, a] = max((b * u).real for b in support[a]) < H
        return inside[p, a]

    V = {}

    def idx(p, l):
        return V.setdefault((p, l), len(V) + 1)

    S = Solver(name="cd19")

    def one(L):
        S.add_clause(L)
        for a, b in combinations(L, 2):
            S.add_clause([-a, -b])

    def step(p, i):
        u = idx(p, 72 + i)
        for k in range(3):
            inc = [-u]
            for f in (0, 1):
                h = 6 * i + 3 * f + k
                a, b = shift[h]
                q = p - a
                pos.setdefault(q, pos[p] - b)
                m = (i + 1 - 2 * f) % 12
                if has(q, m):
                    inc.append(idx(p, h))
                    yield q, m
            one(inc)
        for f in (0, 1):
            m = (i - 1 + 2 * f) % 12
            out = [u]
            for k in range(3):
                h = 6 * m + 3 * f + k
                a, b = shift[h]
                q = p + a
                pos.setdefault(q, pos[p] + b)
                if has(q, m):
                    out.append(idx(q, h))
                    yield q, m
            one(out)

    try:
        Q = [(0, i) for i in range(12) if has(0, i)]
        done = set(Q)
        for level in range(depth + 1):
            R = []
            for p, i in Q:
                for l in step(p, i):
                    if l not in done:
                        done.add(l)
                        R.append(l)
                if len(V) > cap:
                    break
            S.conf_budget(limit)
            val = S.solve_limited()
            if val is not True or len(V) > cap:
                break
            Q = R
        return [
            seq,
            trial,
            level,
            len(done),
            len(V),
            val,
            S.accum_stats()["conflicts"],
            round(monotonic() - tick, 4),
            par,
        ]
    finally:
        S.delete()


if __name__ == "__main__":
    workers, dep, cap, lim, n, *args = map(int, sys.argv[1:])
    import os

    params = list(choices())
    previous = os.environ.get("ORBIT_PREVIOUS", "")
    exclude = set()
    if previous:
        with open(previous) as f:
            for row in map(json.loads, f):
                if row[5] is False:
                    exclude.add(row[0])
    start = int(os.environ.get("ORBIT_START", "0"))
    with Pool(workers, maxtasksperchild=3) as pool:
        for trial in range(start, start + n):
            jobs = [
                (i, p, trial, dep, lim, cap)
                for i, p in enumerate(params)
                if i not in exclude and (args == [] or p[3] in args)
            ]
            for row in pool.imap_unordered(run, jobs):
                print(json.dumps(row), flush=True)
