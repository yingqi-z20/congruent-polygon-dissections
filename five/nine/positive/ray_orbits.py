"""Enlarge genuine finite neighbourhoods in the two remaining directions.
When possible, try to join a boundary solution to a mod-five interior.
The latter condition is optional. These are searches on generic orbits,
not a way to certify a polygonal construction.
"""

from itertools import combinations
from cmath import exp, pi
from math import cos
import sys, time, json
from multiprocessing import Pool
from random import Random
from pysat.solvers import Solver
from blocks import basis

r = exp(2j * pi / 9)
normal = [-(r**i) for i in range(9)]
H = normal[4].real


def patterns(ang):
    if ang == 110:
        return (0, 0, 0, 1, 3, 1), ((0, 2), (0, 4), (2, 3))
    # 240 and 60 have the same conjugate ratio relative to their respective t.
    return (0, 0, 0, 1, 1, 1), ((0, 2),) * 3


def cases(depth):
    a = 2 * cos(pi / 9)
    b = 2 * cos(2 * pi / 9)
    for i, j in [
        (0, 0),
        (-1, -1),
        (-2, -2),
        (-3, -3),
        (1, 0),
        (-2, 1),
        (-3, 0),
        (0, -3),
        (2, -3),
        (-1, -3),
        (-3, 1),
    ]:
        for angle in (110, 240):
            t = (r - 1) / 60 if angle == 110 else r**6 / 15
            t /= a**i * b**j
            if abs(t) > 0.196:
                continue
            rng = Random(5616737 + 101 * i + j)
            for idx in range(24):
                if idx == 0:
                    point = 1 - 1.0e-8
                elif idx < 9:
                    point = (1 + (r - 1) * rng.random()) * (1 - 1.0e-8)
                else:
                    point = (1 + (r - 1) * min(0.5, rng.random() * abs(t) * 2.1)) * (
                        1 - abs(t) * rng.random() ** 2
                    )
                yield (angle, i, j, idx, t, point, depth)


def test(case):
    angle, i0, j0, idx, t, z, d0 = case
    d = d0 if angle == 110 else d0 - 2
    tic = time.monotonic()
    sgn = (-1) ** (angle // 10)
    shift = [basis(i) for i in range(9)] + [
        tuple(sgn * x for x in basis(i - 5 * (angle // 10))) for i in range(9)
    ]
    base = 2 * d + 9
    paths = [sum(a * base**k for k, a in enumerate(v)) for v in shift]
    dirs = [sum(t * a * r**k for k, a in enumerate(v)) for v in shift]
    assert all(abs(dirs[9 + j] - r**j * t.conjugate()) < 1.0e-10 for j in range(9))
    weights, groups = patterns(angle)
    col = [sum(a * b for a, b in zip(v, weights)) % 5 for v in shift]
    ht = {0: min(H - (n * z).real for n in normal)}
    pt = {0: z}
    ph = {0: 0}

    def neigh(x, h, sign):
        v = x + sign * paths[h]
        if v not in ht:
            p = pt[x] + sign * dirs[h]
            pt[v] = p
            ht[v] = min(H - (p * n).real for n in normal)
            ph[v] = (ph[x] + sign * col[h]) % 5
        return v if ht[v] > 0.0 else None

    S = Solver(name="cd19")
    E = {}

    def amo(L):
        S.add_clause(L)
        for a, b in combinations(L, 2):
            S.add_clause([-a, -b])

    def literal(x, j):
        return E.setdefault((x, j), len(E) + 1)

    def step(x, i):
        l = literal(x, 18 + i)
        for k in range(i, 9, 3):
            a = [-l]
            for h in (k, k + 9):
                v = neigh(x, h, -1)
                if v is not None:
                    a.append(literal(x, h))
                    yield v, (i + (1 if h < 9 else -1)) % 3
            amo(a)
        for j in ((i - 1) % 3, (i + 1) % 3 + 9):
            a = [l]
            for h in range(j, j + 9, 3):
                v = neigh(x, h, 1)
                if v is not None:
                    a.append(literal(v, h))
                    yield v, j % 3
            amo(a)

    L = [(0, i) for i in range(3)]
    seen = set(L)
    out = []
    try:
        for depth in range(d + 1):
            inc = []
            for x, i in L:
                for v, j in step(x, i):
                    if (v, j) not in seen:
                        seen.add((v, j))
                        inc.append((v, j))
            S.conf_budget(4500)
            stat = S.solve_limited()
            out.append([depth, len(seen), len(E), stat, S.accum_stats()["conflicts"]])
            if stat is not True:
                break
            L = inc
        pat = []
        if stat:
            for cut in (1.0, 1.75, 2.5, 3.25):
                pinned = [
                    (x, i - 18, e)
                    for (x, i), e in E.items()
                    if i >= 18 and ht[x] > cut * abs(t)
                ]
                if len(pinned) < 3:
                    break
                for phase in range(5):
                    ass = [
                        e if (ph[x] + phase) % 5 in groups[i] else -e
                        for x, i, e in pinned
                    ]
                    S.conf_budget(1400)
                    ans = S.solve_limited(assumptions=ass)
                    if ans:
                        pat.append([cut, phase, len(pinned)])
                        break
                if pat:
                    break
        return [angle, i0, j0, idx, abs(t), out[-1], pat, round(time.monotonic() - tic, 4)]
    finally:
        S.delete()


if __name__ == "__main__":
    p, d = map(int, sys.argv[1:3])
    with Pool(p, maxtasksperchild=3) as pool:
        for row in pool.imap_unordered(test, list(cases(d))):
            print(json.dumps(row), flush=True)
