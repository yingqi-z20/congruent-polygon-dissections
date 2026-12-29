"""Test exact arithmetic candidates on physical orbits, by floating SAT."""

from math import cos, pi
from itertools import product
from multiprocessing import Pool
import json, sys
from orbit18 import test as test18
from ray_orbits import test as test9, r
from random import Random


def units(m, bound):
    b = 2 * cos(pi / 9)
    c = 2 * cos(2 * pi / 9)
    baseline = 705 if m == 18 else 231705285
    for i, j in sorted(
        product(range(-bound, bound + 1), repeat=2),
        key=lambda ij: (max(map(abs, ij)), sum(map(abs, ij)), ij),
    ):
        N = baseline * b**i * c**j
        if m == 18 and 6 < N < 13:
            yield i, j, N
        if m == 9 and 10.1 < N < 26:
            yield i, j, N


def cases(m, n, d):
    for k, (i, j, N) in enumerate(units(m, 50)):
        if k >= n:
            break
        if m == 18:
            for q in range(4):
                yield (m, i, j, N, (12, k, 1 / N, q, d, 8000))
        else:
            R = Random(71279 + k)
            for q in range(4):
                p = (
                    1
                    if q == 0
                    else (1 + (r - 1) * R.random())
                    * (1 - (R.random() ** 2 if q > 1 else 0.0) / N)
                )
                yield (m, i, j, N, (240, i, j, q, r**6 / N, p * (1 - 1.0e-7), d + 2))


def run(case):
    m, i, j, N, job = case
    return [m, i, j, N, (test18 if m == 18 else test9)(job)]


if __name__ == "__main__":
    p, m, n, d = map(int, sys.argv[1:])
    with Pool(p, maxtasksperchild=1) as pool:
        for row in pool.imap_unordered(run, list(cases(m, n, d))):
            print(json.dumps(row), flush=True)
