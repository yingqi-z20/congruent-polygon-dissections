"""Ninefold subgroup with three images rotated by 0 and +/-R.
Look for local extensions at increasingly large windows by SAT. The
incidence keys are cyclotomic. Containment here is floating point.
"""

import json, sys
from cmath import exp
from math import pi, gcd, cos
from random import Random
from functools import lru_cache
from itertools import combinations
from time import monotonic
from multiprocessing import Pool
from pysat.solvers import Solver
from orbit_c import basis


@lru_cache(None)
def context(m):
    h = m // 9
    z = [exp(2j * pi * j / m) for j in range(m)]
    # Injection of linear combinations with <=100 signed summands.
    Z = basis(m)
    M = 201 * max(abs(a) for row in Z for a in row) + 1
    B = [sum(a * M**j for j, a in enumerate(row)) for row in Z]
    rotations = [0, h, 2 * h, 3 * h, 4 * h, 5 * h, 6 * h, 7 * h, 8 * h]
    return z, B, rotations


def run(spec, trial, limit, cap, depth):
    tick = monotonic()
    m, k, b, d, n, oc, rot = spec
    h = m // 9
    z, B, rotations = context(m)
    r = h * b
    q = z[k]
    o = oc / n
    W = z[rot]
    y = z[d] / n
    assert depth < 90
    rng = Random(422789 * trial + m * 71 + k)
    if trial < 9:
        root = o + W * z[trial * h] * (1 - 2.17e-7 + 6.1e-8j)
    elif trial < 18:
        root = o + W * z[(trial - 9) * h] * (1 + z[h]) / 2 * (1 - 1.59e-7 + 8.9e-8j)
    elif trial % 2:
        root = o + W * z[h * rng.randrange(9)] * (1 + (z[h] - 1) * rng.random()) * (
            1 - rng.random() ** 3
        )
    else:
        root = o + exp(2j * pi * rng.random()) * rng.random()
    normals = [-W.conjugate() * z[i] for i in rotations]
    bound = cos(pi / 9)

    def inside(p):
        return (
            abs(p - o) < 1.000000001
            and max((a * (p - o)).real for a in normals) < bound
        )

    def turn(p, t):
        j, s, u = p
        return (j + t) % m, s, u

    def S(p):
        j, s, u = p
        return (-j) % m, 1 - s, u

    def add(p, sign):
        j, s, u = p
        return j, s, u + sign * B[((d - j) * (1 - 2 * s)) % m]

    def inv(p):
        return turn(add(p, -1), -k)

    def fw(p):
        return add(turn(p, k), 1)

    work = [((0, 0), root)]
    known = {(0, 0): root}

    def queue(p, x):
        j, s, u = p
        j1 = (-j if s else j) % h
        t = (j1, u)
        v = (x.conjugate() if s else x) * z[(j1 + (j if s else -j)) % m]
        if t not in known:
            known[t] = v
            nxt.append((t, v))
        else:
            assert abs(known[t] - v) < 1e-8

    V = {}

    def var(p, x):
        if p not in V:
            ok = (
                inside(x)
                and inside(x * z[r])
                and inside(x * z[-r])
                and inside(y + q * x)
                and inside((y + q * x).conjugate())
            )
            V[p] = len(V) + 1 if ok else 0
        return V[p]

    sol = Solver(name="cd19")
    try:
        for level in range(depth + 1):
            nxt = []
            for (j, u), root in work:
                for i in rotations:
                    f = turn((j, 0, u), i)
                    v = root * z[i]
                    for t, x in [(f, v), (S(f), v.conjugate())]:
                        if not inside(x):
                            continue
                        L = [var(turn(t, l), x * z[l]) for l in (0, r, -r)]
                        if L[0]:
                            queue(fw(t), y + q * x)
                        for target, val in [(t, x), (S(t), x.conjugate())]:
                            p = inv(target)
                            a = (val - y) / q
                            if var(p, a):
                                L.append(V[p])
                                queue(p, a)
                        L = [a for a in L if a]
                        sol.add_clause(L)
                        for a, b in combinations(L, 2):
                            sol.add_clause([-a, -b])
                if len(V) >= cap:
                    break
            sol.conf_budget(limit)
            val = sol.solve_limited()
            if val is not True or not nxt or len(V) >= cap:
                break
            work = nxt
        return [
            spec,
            trial,
            level,
            len(V),
            len(known),
            val,
            sol.accum_stats()["conflicts"],
            round(monotonic() - tick, 4),
        ]
    finally:
        sol.delete()


def configs(M):
    for m in M:
        h = m // 9
        for b in (1, 2, 4):
            for k in range(1, m // 2):
                if gcd(k, h) != 1:
                    continue
                if m in (126, 252):
                    if (k * pow(b, -1, 9)) % 9 not in ({1, 8} if m == 126 else {2, 7}):
                        continue
                for d in range(0, m, max(1, m // 36)):
                    for n in (3, 6, 15, 40):
                        for oc, rot in [(0, 0), (1, 0), (-1, 0), (0, 1), (0, h // 4)]:
                            yield (m, k, b, d, n, oc, rot)


def test(args):
    p, limit, cap, depth, count = args
    t = [0, 1, 9, 10, 2, 11, 3, 4, 5, 12, 13, 6, 7, 8, 14, 15, 16, 17] + list(
        range(18, count)
    )
    out = []
    for j in t[:count]:
        row = run(p, j, limit, cap, depth)
        out.append(row)
        if row[5] is False:
            break
    return out


if __name__ == "__main__":
    workers, limit, cap, depth, count, num = map(int, sys.argv[1:7])
    if sys.argv[7].endswith(".jsonl"):
        L = [
            tuple(a[0][0])
            for a in map(json.loads, open(sys.argv[7]))
            if a[-1][5] is not False
        ]
    else:
        L = list(dict.fromkeys(configs(map(int, sys.argv[7:]))))
    Random(122887).shuffle(L)
    with Pool(workers, maxtasksperchild=100) as pool:
        for row in pool.imap_unordered(
            test, ((p, limit, cap, depth, count) for p in L[: num or None])
        ):
            print(json.dumps(row), flush=True)
