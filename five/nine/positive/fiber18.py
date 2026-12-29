"""All points on finite families of intersecting triangular lattice slices.
Here u=-r, t=w/N. Two target phases share each lattice direction.
A feasible window is only a local solution.
"""

from itertools import combinations, product
from math import ceil
from random import Random
from multiprocessing import Pool
from time import monotonic
import json, sys
from pysat.solvers import Solver
from common import packet
from orbit_units import units, r
from ray_orbits import normal, H


def solve(case):
    a, b, N, d, seed, limit = case
    tick = monotonic()
    w = r**3
    t = w / N
    rnd = Random(1158737 + 321 * a + b + seed)
    if seed == 0:
        z = 1 - 1.0e-7
    elif seed == 1:
        z = (1 + r) / 2 * (1 - 1.0e-7)
    elif seed % 2:
        z = (1 + (r - 1) * rnd.random()) * (1 - rnd.random() / N)
    else:
        z = 0.5 * (rnd.random() + 1j * rnd.random())
    S = Solver(name="cd19")
    ids = {}

    def exactly(L):
        S.add_clause(L)
        for x, y in combinations(L, 2):
            S.add_clause([-x, -y])

    C = 4 * ceil(N) + 10 * d + 51
    vec = [C**j for j in range(6)]
    vec.extend([-vec[k] - vec[k + 3] for k in range(3)])
    dim = packet(d, "hex")

    def Z(i, v):
        return ids.setdefault((i, v), len(ids) + 1)

    # Reserve auxiliary IDs locally per slice, and store only Z values at crossings.
    count = 0
    next_id = 6 * len(dim) ** 3 + 1

    def add_slice(i, offset, prefix):
        nonlocal count, next_id
        center = -offset / (t * r**i)
        y0 = center.imag / w.imag
        x0 = center.real + 0.5 * y0
        R = ceil(N * 1.16) + 2
        points = [{}, {}]
        for x, y in product(
            range(round(x0) - R, round(x0) + R + 1),
            range(round(y0) - R, round(y0) + R + 1),
        ):
            p = offset + t * r**i * (x + y * w)
            if abs(p) > 1:
                continue
            v = prefix + x * vec[i] + y * vec[i + 3]
            value = [(m * p).real for m in normal]
            for sign, available in enumerate((max(value) < H, min(value) > -H)):
                if not available:
                    continue
                cross = max(abs(x), abs(y), abs(x - y)) <= d
                points[sign][v] = (cross, next_id)
                count += 1
                next_id += 9
        for j in (i, i + 3):
            s = (-1) ** j
            targets = points[j % 2]
            sources = points[1 - j % 2]
            shifts = [s * vec[i + 3 * k] for k in range(3)]
            for v, (cross, id0) in targets.items():
                z = Z(j, v) if cross else id0
                for k in range(3):
                    L = [-z]
                    for b1 in range(2):
                        if v - shifts[(k + b1) % 3] in sources:
                            L.append(id0 + 1 + k + 3 * b1)
                    exactly(L)
            for v, (cross, id0) in sources.items():
                for b1 in range(2):
                    j0 = (j + 1 - 2 * b1) % 6
                    z = Z(j0, v) if cross else id0 + 7 + b1
                    L = [z]
                    for k in range(3):
                        q = v + shifts[(k + b1) % 3]
                        if q in targets:
                            L.append(targets[q][1] + 1 + k + 3 * b1)
                    exactly(L)

    try:
        for i in range(3):
            for (x, y), (u, v) in product(dim, repeat=2):
                k = (i + 1) % 3
                h = (i + 2) % 3
                prefix = x * vec[k] + y * vec[k + 3] + u * vec[h] + v * vec[h + 3]
                offset = z + t * ((x + y * w) * r**k + (u + v * w) * r**h)
                add_slice(i, offset, prefix)
        assert len(ids) < 6 * len(dim) ** 3 + 1
        S.conf_budget(limit)
        val = S.solve_limited()
        return [
            *case,
            count,
            len(ids),
            next_id,
            val,
            S.accum_stats()["conflicts"],
            round(monotonic() - tick, 3),
        ]
    finally:
        S.delete()


def tasks(d, n, limit):
    for j, (a, b, N) in enumerate(units(18, 50)):
        if j >= 20:
            break
        if d > 1 and not 8.5 < N < 12.45:
            continue
        for seed in range(n):
            yield (a, b, N, d, seed, limit)


if __name__ == "__main__":
    p, d, n, limit = map(int, sys.argv[1:])
    with Pool(p, maxtasksperchild=2) as pool:
        for row in pool.imap_unordered(solve, list(tasks(d, n, limit))):
            print(json.dumps(row), flush=True)
