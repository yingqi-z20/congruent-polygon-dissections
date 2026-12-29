"""Find a symmetric Y and match the 3+2 components.
The formulation permits further subdivision of Y. No floating point hit
is by itself a positive certificate.
"""

from itertools import combinations
from multiprocessing import Pool
from time import monotonic
import json
import sys
import math
import numpy as np
from pysat.solvers import Solver
from cells import apothem as H, normal, unit, cases, cuts, w


def params():
    yield from cases()
    # unit-parametrized shifts and the order-36 exception
    b = 2 * math.cos(math.pi / 9)
    for a in [10, 50, 70, 110, 130, 170, 40, 220]:
        for y in [1 / 5, 1 / 10, (2 - b), (b * b - 3), 1 / 3, 1 / 4, 1 / 8]:
            for x in [0, 1, -1, 2, -2]:
                z = (1 - w) * y * (1j * math.sin(2 * math.pi / 9))
                z = complex(x * z.imag, abs(z.imag))
                yield a, float(np.angle(z, deg=True)), abs(z), 0.0


def polygon(x, c):
    return ((x + c)[:, None] * normal).real.max(axis=1) < H


class Candidate:
    def __init__(self, p, kind):
        ang, theta, length, c = p
        self.c = c
        self.u = unit(ang)
        self.t = unit(theta) * length
        self.kind = kind
        self.D = self.t - self.t.conjugate()
        self.L = (1 - w) * self.D
        self.width = abs(self.L)
        h = math.ceil((1 + abs(c) + abs(self.D) + abs(self.t)) * 1.16 / self.width) + 3
        if h > 51:
            raise OverflowError
        a, b = np.mgrid[-h : h + 1, -h : h + 1]
        indices = (a + w * b).ravel()
        self.points = self.L * indices
        keep = (
            abs(self.points) < 1 + abs(c) + abs(self.D) + abs(self.t) + 2 * self.width
        )
        self.indices = np.flatnonzero(keep)
        self.points = self.points[keep]
        self.stride = 2 * h + 1
        # d0=0, d1=(-1,-1), d2=(-1,0)
        self.adj = [0, -self.stride - 1, -self.stride]
        self.table = {}
        self.nv = 0
        self.sol = Solver(name="cd19")
        self.edges = 0
        self.cell = cuts(self.t, c, kind) if kind < 6 else None
        self.count = 0

    def fresh(self):
        self.nv += 1
        return self.nv

    def index(self, y):
        p = y[:, None] * np.array([1, w, w**2])
        mask = polygon(p.ravel(), self.c).reshape(-1, 3).all(axis=1)
        loc = np.flatnonzero(mask)
        z = p[loc, np.argmax(p[loc].real, axis=1)]
        z = z.real + 1j * np.abs(z.imag)
        if self.kind < 6:
            d = np.searchsorted(self.cell, H - (z[:, None] * normal).real)
        elif 6 <= self.kind < 10:
            # triangular grid in fundamental sector
            y = z.imag * (2 / np.sqrt(3))
            x = z.real - 0.5 * y
            side = (5, 10, 15, 30)[self.kind - 6]
            d = np.floor(np.c_[x, y, x + y] * side)
        else:
            # each half-edge splits into the same number of small triangles
            k = (z.imag > z.real * math.tan(math.pi / 9)).astype(int) + (
                z.imag > z.real * math.tan(2 * math.pi / 9)
            ).astype(int)
            q = z / unit(40 * k)
            v = np.where(k % 2 == 0, q, q.conj())
            m = (5, 10, 15, 30, 45, 60)[self.kind - 10]
            # encode via all three outer normals in the chosen sector
            d = np.c_[k, np.floor((v[:, None] * normal[[3, 4, 5]]).real * m)]
        ids = np.zeros(len(p), dtype=np.int32)
        for i, ds in zip(loc, d.astype("<i2")):
            k = ds.tobytes()
            j = self.table.get(k)
            if j is None:
                self.table[k] = j = self.fresh()
            ids[i] = j
        return ids

    def one(self, v):
        self.sol.add_clause(v)
        for a, b in combinations(v, 2):
            self.sol.add_clause([-a, -b])

    def add(self, z):
        x = z + self.points
        A = self.index(x / self.u)
        B = self.index(self.u * (x + self.D))
        a = {int(self.indices[j]): [-int(A[j])] for j in np.flatnonzero(A)}
        b = {int(self.indices[j]): [-int(B[j])] for j in np.flatnonzero(B)}
        for k in range(3):
            y = x * (w**k) + self.t
            loc = np.flatnonzero(polygon(y, self.c))
            for i, f in zip(self.indices[loc].tolist(), self.index(y[loc]).tolist()):
                v = [f] if f else []
                for side, id0 in [(a, i), (b, i + self.adj[k])]:
                    if id0 in side:
                        vv = self.fresh()
                        v.append(vv)
                        side[id0].append(vv)
                        self.edges += 1
                self.one(v)
        for v in [*a.values(), *b.values()]:
            self.one(v)
        self.count += 1

    def solve(self, limit):
        self.sol.conf_budget(limit)
        return self.sol.solve_limited()

    def save(self, path):
        model = set(self.sol.get_model())
        keys = np.asarray(
            [np.frombuffer(key, dtype="<i2") for key in self.table.keys()]
        )
        mask = np.array([v in model for v in self.table.values()])
        np.savez_compressed(
            path, keys=keys, mask=mask, levels=[] if self.cell is None else self.cell
        )


params0 = list(params())


def test(item):
    i, kind, cap, limit = item
    t0 = monotonic()
    p = params0[i]
    base = dict(i=i, k=kind, p=p)
    rng = np.random.default_rng(i * 101 + 130519)
    try:
        a = Candidate(p, kind)
    except OverflowError:
        return dict(**base, status="narrow")
    try:
        for it in range(cap):
            v = (rng.random() - 0.5) + (rng.random() - 0.5) * w
            a.add(a.L * v)
            if it in (0, 2, 5, 9) or it % 10 == 0 or it + 1 == cap or a.nv >= 240000:
                val = a.solve(limit)
                if val is False or a.nv >= 240000 or (val is None and a.nv > 100000):
                    break
        item = dict(
            **base,
            n=a.count,
            h=len(a.table),
            vars=a.nv,
            s=round(monotonic() - t0, 3),
            status=val,
        )
        if val:
            name = "match-%d-%d-%d.npz" % (i, kind, a.count)
            a.save(name)
            item["path"] = name
        return item
    finally:
        a.sol.delete()


if __name__ == "__main__":
    n, lo, hi, cap, limit = map(int, sys.argv[1:6])
    kinds = list(map(int, sys.argv[6:]))
    work = [
        (i, kind, cap, limit)
        for kind in kinds
        for i in range(lo, min(len(params0), hi))
    ]
    with Pool(n, maxtasksperchild=12) as pool:
        for result in pool.imap_unordered(test, work):
            print(json.dumps(result), flush=True)
