"""Seams whose real linear form is integral on a triangular sublattice.
Exact cubic checks are used after the candidate-generation step.
"""

import sys, json
from multiprocessing import Pool
from collections import defaultdict
from itertools import product
from jump import data, trial
from seams import D, C, lo
import numpy as np


def choices(R):
    # L(1)=a, L(w)=b. Enumerate small and nearly integral forms.
    c = np.array([x + y * lo / D + z * (lo / D) ** 2 for x, y, z in C])
    A, B = (2 * c + np.roll(c, 3)) / 3, (c + 2 * np.roll(c, 3)) / 3
    # high symmetry cases first
    seen = set()
    for x, y in [
        (1, 0),
        (1, 1),
        (1, -1),
        (1, -2),
        (0, 1),
        (2, -1),
        (1, 2),
        (1, -3),
        (2, 1),
    ]:
        for r in range(1, R * 6 + 1):
            a, b = r * x, r * y
            if r % 5 and np.max(np.abs(a * A + b * B - np.rint(a * A + b * B))) < 0.15:
                if (a, b) not in seen:
                    seen.add((a, b))
                    yield a, b
    B0 = np.arange(-R, R + 1)
    Y = B0[:, None] * B
    for a in range(1, R + 1):
        v = A[1] * a + Y[:, 1]
        idx = np.where(np.abs(v - np.rint(v)) < 0.09)[0]
        for j in (4, 2, 5, 7, 8):
            v = A[j] * a + Y[idx, j]
            idx = idx[np.abs(v - np.rint(v)) < 0.09]
        for i in idx:
            b = int(B0[i])
            if (a % 5 or b % 5) and (a, b) not in seen:
                yield a, b


def cubic(a, b, rot):
    base = 3 * D**2

    def step(j):
        x, y, z = [(2 * a + b) * s + (a + 2 * b) * t for s, t in zip(C[j], C[j - 3])]
        s = x * D**2 + y * lo * D + z * lo**2
        v = (s + base // 2) // base
        return s - v * base, v % 5, (abs(y) + 4 * abs(z)) * D

    u, w, e = map(tuple, zip(*(step((j - rot) % 9) for j in range(9))))
    assert max(abs(k) for k in u) < base // 5
    assert all(u[j] + u[j + 3] + u[j + 6] == 0 for j in range(3))
    return u, w[:6], max(e)


def tasks(R, num, d, ms):
    table = defaultdict(list)
    for angle in (110, 240):
        for j, (w, m) in enumerate(data(angle)):
            table[w].append((angle, j))
    count = 0
    done = set()
    for a, b in choices(R):
        for rot in range(3):
            u, w, _ = cubic(a, b, rot)
            for angle, j in table[w]:
                sig = angle, j, rot, tuple((x > 0) - (x < 0) for x in u)
                if sig in done:
                    continue
                done.add(sig)
                yield (angle, j, a, b, rot, 1, d, ms)
                count += 1
                if count >= num:
                    return


def work(args):
    angle, j, a, b, r, s, d, ms = args
    u, w, e = cubic(a, b, r)
    assert data(angle)[j][0] == w
    n = 105 * max(1, d)
    B = 200 * n * (1 + abs(a) + abs(b))
    assert B**2 * (2 * n * e + 2 * n) < D**2
    shifts = (
        u
        + (tuple(-u[k - 1] for k in range(9)) if angle == 110 else u[6:] + u[:6])
        + (0,)
    )
    v, t, model = trial(angle, j, 0, s, d, ms, shifts)
    return [*args, v, t, model]


if __name__ == "__main__":
    p, R, num, d, ms = map(int, sys.argv[1:6])
    if len(sys.argv) > 6:
        jobs = [
            (*row[:6], d, ms)
            for row in map(json.loads, open(sys.argv[6]))
            if "unsat" not in row[8]
        ]
    else:
        jobs = tasks(R, num, d, ms)
    with Pool(p, maxtasksperchild=120) as pool:
        for row in pool.imap_unordered(work, jobs):
            print(json.dumps(row), flush=True)
