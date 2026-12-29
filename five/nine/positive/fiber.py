"""Triangular-lattice slices for t=w^2/N in the 3+2 model.
Use *all* points in each slice. Impose a common interior colouring on
the three layers optionally. The search is on a generic orbit only.
"""

from itertools import combinations, product
from cmath import pi, exp
from math import ceil, cos
from random import Random
from time import monotonic
import sys, json
from multiprocessing import Pool
from pysat.solvers import Solver
from common import packet
from ray_orbits import patterns

r = exp(2j * pi / 9)
w = r**3
normals = [-(r**j) for j in range(9)]
h = cos(pi / 9)


def test(case):
    tick = monotonic()
    index, N, d, seed, pts, limit = case
    t = w * w / N
    z = pts
    S = Solver(name="cd19")
    ids = {}
    weights, groups = patterns(240)

    def exactly(L):
        S.add_clause(L)
        for a, b in combinations(L, 2):
            S.add_clause([-a, -b])

    def code(p):
        return sum((x + 32) * C**j for j, x in enumerate(p))

    def indexof(x, i):
        return ids.setdefault((x, i), len(ids) + 1)

    C = 4 * ceil(N) + 4 * d + 99
    vec = [C**j for j in range(6)]
    vec += [-vec[j] - vec[j + 3] for j in range(3)]
    U = packet(d, "hex")
    levels = {}
    color = {}
    count = 0
    try:
        for i in range(3):
            for (x1, y1), (x2, y2) in product(U, repeat=2):
                a = [0] * 6
                a[(i + 1) % 3], a[(i + 1) % 3 + 3] = x1, y1
                a[(i + 2) % 3], a[(i + 2) % 3 + 3] = x2, y2
                offset = z + sum(t * x * (r**j) for j, x in enumerate(a))
                center = -offset / (t * r**i)
                y0 = center.imag / w.imag
                x0 = center.real + 0.5 * y0
                points = set()
                L = ceil(1.16 * N) + 2
                for x, y in product(
                    range(round(x0) - L, round(x0) + L + 1),
                    range(round(y0) - L, round(y0) + L + 1),
                ):
                    p = offset + t * r**i * (x + y * w)
                    if abs(p) > 1:
                        continue
                    lev = h - max((p * m).real for m in normals)
                    if lev <= 0:
                        continue
                    a[i], a[i + 3] = x, y
                    v = code(a)
                    points.add(v)
                    levels[v] = lev * N
                    color[v] = sum(b * c for b, c in zip(a, weights)) % 5
                count += len(points)
                for v in sorted(points):
                    for k in range(i, 9, 3):
                        arr = [-indexof(v, i)]
                        if v - vec[k] in points:
                            arr.append(indexof(v, k + 3))
                        if v - vec[(k + 6) % 9] in points:
                            arr.append(indexof(v, k + 12))
                        exactly(arr)
                    for typ in (0, 1):
                        arr = [indexof(v, (i + 1 - 2 * typ) % 3)]
                        for k in range(i, 9, 3):
                            q = v + vec[(k + 6 * typ) % 9]
                            if q in points:
                                arr.append(indexof(q, k + 3 + 9 * typ))
                        exactly(arr)
        out = []
        for cut in (
            0.75,
            1.0,
            1.25,
            1.5,
            1.75,
            2.0,
            2.5,
            3.0,
            4.0,
            5.0,
            7.0,
            10.0,
            1e4,
        ):
            pins = [
                (i, color[v], e)
                for (v, i), e in ids.items()
                if i < 3 and levels[v] > cut
            ]
            val = None
            for phase in range(5 if pins else 1):
                ass = [e if (k + phase) % 5 in groups[i] else -e for i, k, e in pins]
                S.conf_budget(limit)
                ok = S.solve_limited(assumptions=ass)
                if ok:
                    val = phase
                    break
                if ok == None:
                    val = -1
            out.append([cut, len(pins), val])
            if (val != None and val >= 0) or not pins:
                break
        return [
            index,
            N,
            d,
            seed,
            count,
            len(ids),
            out,
            S.accum_stats()["conflicts"],
            round(monotonic() - tick, 3),
        ]
    finally:
        S.delete()


def tasks(d, limit, n):
    a, b = 2 * cos(pi / 9), 2 * cos(2 * pi / 9)
    for index, N in enumerate(
        [15.0, 30.0, 15 * a / b, 15 / a, 15 / b, 15 / a / b, 15 * b / a, 15 * a / b / b]
    ):
        if d > 1 and N > 20:
            continue
        rnd = Random(356214 + index)
        for seed in range(n):
            if seed == 0:
                z = 1 - 1.0e-7
            elif seed == 1:
                z = 1.0e-7j
            elif seed % 2:
                z = (1 + (r - 1) * rnd.random()) * (1 - rnd.random() / N)
            else:
                z = (rnd.random() - 0.5) + 1j * (rnd.random() - 0.5)
            yield index, N, d, seed, z, limit


if __name__ == "__main__":
    p, d, limit, n = map(int, sys.argv[1:])
    with Pool(p, maxtasksperchild=2) as pool:
        for row in pool.imap_unordered(test, list(tasks(d, limit, n))):
            print(json.dumps(row), flush=True)
