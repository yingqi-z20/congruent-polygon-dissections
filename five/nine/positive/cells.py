"""Constructive search for the actual 3+2 placements.
A SAT assignment chooses two-dimensional cells of the prototype. A hit is
a proposal only. All computations in this file use floating point.
"""

from itertools import combinations
from time import monotonic
import sys
import math
import json
import numpy as np
from pysat.solvers import Solver

r = np.exp(2j * np.pi / 9)
w = r**3
normal = -np.conj(r ** np.arange(9))
apothem = math.cos(math.pi / 9)


def unit(deg):
    return np.exp((1j * math.pi / 180) * deg)


def cases():
    # Edge lengths in units with circumradius one.
    e = abs(r - 1)
    scale = e / (5 * math.sqrt(3))
    b = 2 * math.cos(math.pi / 9)
    regular = [
        scale,
        scale / 2,
        scale * 2,
        scale * 3,
        e / 15,
        e / 30,
        e / 60,
        e / 120,
        e / 5,
        e / 10,
        e / 20,
        scale * b,
        scale / b,
        scale * (b - 1),
        scale / (b - 1),
        scale * (b**2 - 2),
        scale / (b**2 - 2),
        scale * (b**2 - b - 2),
        scale / (b**2 - b - 2),
    ]
    # Both placements related by conjugation are included for t.
    for length in regular:
        for theta in [
            110,
            90,
            130,
            100,
            120,
            140,
            70,
            50,
            80,
            60,
            40,
            20,
            160,
            10,
            30,
            150,
            170,
        ]:
            for sign in [1, -1]:
                for arg in [40, 220]:
                    yield (arg, sign * theta, float(abs(length)), 0.0)
    for k in range(1, 5):
        for theta in [110, -110, 90, -90, 70, -70, 130, -130, 140, -140, 40, -40]:
            for arg in [40, 220]:
                for j in [-2, -1, 1, 2]:
                    yield (arg, theta, scale / k, j * scale / k)


def cuts(t, c, kind):
    # Parallel cuts measured from the nine support lines. The grids
    # include the first translated supports, and low-order iterates.
    q = np.real(normal * t)
    v = np.unique(np.round(np.r_[q, -q, c * normal.real, -c * normal.real, 0.0], 12))
    h = apothem
    if kind == 0:
        a = np.r_[v, v * 2, v * 3]
    elif kind <= 3:
        a = v
        for _ in range(kind):
            a = np.unique(np.round(np.add.outer(a, v).ravel(), 11))
    elif kind == 4:
        a = np.r_[v, (np.arange(-15, 16)[:, None] * v[np.abs(v) > 0.001]).ravel(), h]
    else:
        a = np.r_[v, np.add.outer(v, v).ravel(), np.arange(-40, 41) * (h / 20), h]
    # merge numerically coincident cuts
    a = np.sort(np.r_[a, h])
    a = a[(a >= -abs(c) - 1.0e-9) & (a < 2.0 + abs(c))]
    a = a[np.r_[True, np.diff(a) > 2.0e-9]]
    return a


def seeds(rng, b):
    # general points inside P, and a sample with extra weight near dP
    k = rng.integers(0, 9, b)
    edge = r**k * (1 + (r - 1) * rng.random(b))
    a = rng.random(b) ** 0.5
    a[::5] = 1.0 - 0.025 * rng.random(len(a[::5]))
    z = edge * a
    return z.real + 1j * np.abs(z.imag)


class Trial:
    def __init__(self, p, kind):
        arg, theta, length, c = p
        self.t = length * unit(theta)
        self.u = unit(arg)
        self.c = c
        self.levels = cuts(self.t, c, kind)
        self.sol = Solver(name="cd19")
        self.box = {}
        self.reps = []
        self.assign = None
        self.n = 0
        self.cons = 0
        self.collision = False

    def close(self):
        self.sol.delete()

    def index(self, X):
        # Prototype points must fit each of the five copies.
        v = apothem - (X[:, None] * normal).real
        v3 = v.reshape(-1, 3, 3).min(axis=1)
        # rotation by w permutes each triple of parallel support tests
        ok = (
            v3
            >= np.maximum.reduce([(w**j * self.c * normal[:3]).real for j in range(3)])
            - 1.0e-10
        ).all(axis=1)
        ok &= (
            np.max(((self.u * X + self.t + self.c)[:, None] * normal).real, axis=1)
            < apothem + 1.0e-10
        )
        arr = np.zeros(len(X), dtype=np.int32)
        sub = np.flatnonzero(ok)
        codes = np.searchsorted(self.levels, v[ok]).astype("<u2")
        for i, b in zip(sub, codes):
            key = b.tobytes()
            n = self.box.setdefault(key, len(self.box) + 1)
            if n > len(self.reps):
                self.reps.append(X[i])
            arr[i] = n
        return arr

    def add(self, z, limit):
        x = z - self.c
        q = (
            self.index(
                np.concatenate(
                    [
                        x,
                        x * w,
                        x * w * w,
                        (x - self.t) / self.u,
                        (x.conj() - self.t) / self.u,
                    ]
                )
            )
            .reshape(5, -1)
            .T
        )
        self.n += len(q)
        if self.assign is not None:
            # Include all tests. Record whether the previous assignment still works.
            check = np.r_[
                self.assign,
                np.zeros(max(0, len(self.box) + 1 - len(self.assign)), dtype=np.int8),
            ]
            self.collision = np.any(check[q].sum(axis=1) != 1)
        for line in q.tolist():
            a = [p for p in line if p]
            self.sol.add_clause(a)
            for i, j in combinations(a, 2):
                self.sol.add_clause([-i, -j])
            self.cons += 1
            if self.sol.get_status() is False:
                return False
        self.sol.conf_budget(limit)
        val = self.sol.solve_limited()
        if val:
            model = self.sol.get_model()
            self.assign = np.asarray([False] + [v > 0 for v in model])
        return val


def test(item):
    i, kind, stop = item
    p = list(cases())[i]
    tic = monotonic()
    rng = np.random.default_rng(350000 + i)
    a = Trial(p, kind)
    try:
        val = False
        checks = 0
        for b in [512, 2048, 8192, 32768] + [65536] * 10:
            if a.n >= stop:
                break
            val = a.add(seeds(rng, b), 2000)
            if val is not True:
                break
            checks = 0 if a.collision else checks + 1
        result = dict(
            i=i,
            k=kind,
            p=p,
            h=len(a.levels),
            cells=len(a.box),
            n=a.n,
            c=a.cons,
            status=val,
            checks=checks,
            seconds=round(monotonic() - tic, 4),
        )
        if val:
            fn = "prop-%d-%d-%d.npz" % (i, kind, a.n)
            np.savez_compressed(
                fn,
                parameters=p,
                cuts=a.levels,
                keys=np.frombuffer(b"".join(a.box), dtype="<u2").reshape(-1, 9),
                mask=a.assign[1:],
            )
            result["path"] = fn
        return result
    finally:
        a.close()


if __name__ == "__main__":
    from multiprocessing import Pool

    n, start, end, kind, stop = map(int, sys.argv[1:])
    work = [(i, kind, stop) for i in range(start, min(end, len(list(cases()))))]
    with Pool(n, maxtasksperchild=16) as pool:
        for row in pool.imap_unordered(test, work):
            print(json.dumps(row), flush=True)
