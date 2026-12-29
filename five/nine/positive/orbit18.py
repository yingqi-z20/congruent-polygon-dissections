"""Positive tests for u=-r on actual translation orbits, with six phases.
Depth is counted in incidences. Use a prefix of the graph for the test.
"""

from itertools import combinations
from multiprocessing import Pool
from time import monotonic
import json, sys
from math import cos, pi, sin
from cmath import exp
from random import Random
from pysat.solvers import Solver
from blocks import basis

r = exp(2j * pi / 9)
H = cos(pi / 9)
N = [-(r**i) for i in range(9)]


def tasks(depth, count, limit):
    b = 2 * cos(pi / 9)
    c = 2 * cos(2 * pi / 9)
    scale = [1 / n for n in range(3, 16)] + [
        b - 1,
        2 - b,
        b * b - 3,
        c - 1,
        2 - c,
        c * c - 2,
    ]
    scale.extend(
        [
            x**i * y**j / n
            for x, y in [(b, c)]
            for i, j in [(-1, 0), (0, -1), (-1, -1)]
            for n in [2, 3, 4, 5, 6]
        ]
    )
    for j in [10, 12, 28, 9, 11, 24, 25, 29]:
        for k, x in enumerate(scale):
            d = x if j % 2 == 0 else x * 2 * sin(pi / 9)
            if not 0.0603 < d < 0.445:
                continue
            if j not in (10, 12, 28) and not 0.135 < d < 0.29:
                continue
            if j == 12 and d > 0.19:
                continue
            for trial in range(count):
                yield j, k, d, trial, depth, limit


def test(case):
    tick = monotonic()
    j, k, d, trial, depth, limit = case
    t = exp(1j * pi * j / 18) * d
    v = Random(999937 * j + 128851 * k + trial)
    if trial == 0:
        z = 1 - 1.0e-7
    elif trial == 1:
        z = (1 + r) / 2 * (1 - 1.0e-7)
    elif trial % 2 == 0:
        z = (1 + (r - 1) * v.random()) * (1 - d * v.random() ** 2)
    else:
        z = (v.random() + 1j * v.random()) * 0.6
    base = depth * 2 + 9
    shift = []
    for i in range(6):
        for s in range(2):
            for h in range(3):
                ex = i % 3 + 3 * h - 5 * j * s
                e = (-1) ** (i + j * s)
                a = sum(u * base**b for b, u in enumerate(basis(ex))) * e
                step = t * e * r ** (ex % 9)
                assert (
                    abs(
                        step
                        - (-1) ** i * r ** (i % 3 + 3 * h) * (t.conjugate() if s else t)
                    )
                    < 1.0e-9
                )
                shift.append((a, step))
    pos = {0: z}
    inside = {}

    def has(p, i):
        if (p, i % 2) not in inside:
            y = pos[p] * (-1) ** i
            inside[p, i % 2] = max((n * y).real for n in N) < H
        return inside[p, i % 2]

    V = {}

    def idx(p, l):
        return V.setdefault((p, l), len(V) + 1)

    S = Solver(name="cd19")

    def amo(L):
        S.add_clause(L)
        for a, b in combinations(L, 2):
            S.add_clause([-a, -b])

    def step(p, i):
        u = idx(p, 36 + i)
        for k in range(3):
            inc = [-u]
            for f in (0, 1):
                h = 6 * i + 3 * f + k
                a, b = shift[h]
                q = p - a
                pos.setdefault(q, pos[p] - b)
                m = (i + 1 - 2 * f) % 6
                if has(q, m):
                    inc.append(idx(p, h))
                    yield q, m
            amo(inc)
        for f in (0, 1):
            m = (i - 1 + 2 * f) % 6
            out = [u]
            for k in range(3):
                h = 6 * m + 3 * f + k
                a, b = shift[h]
                q = p + a
                pos.setdefault(q, pos[p] + b)
                if has(q, m):
                    out.append(idx(q, h))
                    yield q, m
            amo(out)

    try:
        Q = [(0, i) for i in range(6) if has(0, i)]
        done = set(Q)
        for t0 in range(depth + 1):
            R = []
            for p, i in Q:
                for l in step(p, i):
                    if l not in done:
                        done.add(l)
                        R.append(l)
            S.conf_budget(limit)
            val = S.solve_limited()
            if val is not True or len(V) > 900000:
                break
            Q = R
        return [
            *case,
            t0,
            len(done),
            len(V),
            val,
            S.accum_stats()["conflicts"],
            round(monotonic() - tick, 3),
        ]
    finally:
        S.delete()


if __name__ == "__main__":
    p, depth, count, limit = map(int, sys.argv[1:])
    with Pool(p, maxtasksperchild=3) as pool:
        for row in pool.imap_unordered(test, list(tasks(depth, count, limit))):
            print(json.dumps(row), flush=True)
