"""Join independent lattice constraints by a single symmetric mask on P.
Focus on the two short rays where local SAT gave feasible solutions.
Floating membership tests only. Save any proposed mask for fresh checks.
"""

from math import cos, pi
from itertools import product
from multiprocessing import Pool
from time import monotonic
import numpy as np
import json, sys
from match import Candidate, w, normal, H
from orbit_units import units, r
from common import packet
from critical import cosets


def parameters(m):
    if m == 18:
        yield from (
            (i, j, N) for i, j, N in list(units(18, 50))[:20] if 8.5 < N < 12.45
        )
    elif m == 9:
        yield from list(units(9, 50))[:16]
    elif m == 110:
        b = 2 * cos(pi / 9)
        c = 2 * cos(2 * pi / 9)
        yield (0, 0, 60)
        g = 20 * (2 - c) ** 2
        for i, j in product(range(-2, 3), repeat=2):
            N = g * b**i * c**j
            if 4.25 < N < 20:
                yield i, j, N
    else:
        raise ValueError


def extra_levels(a, k, g):
    # all possible translations of a support by at most k steps.
    # use signs for the layers with mother polygon -P.
    levels = np.array([0.0])
    l = np.r_[a.t * normal, a.t.conjugate() * normal].real
    l = np.unique(np.round(np.r_[l, -l, 0.0], 11))
    for _ in range(k):
        levels = np.unique(np.round(np.add.outer(l, levels).ravel(), 10))
    if g == 1:
        levels = np.r_[levels, 2 * H - levels]
    if g == 2:
        levels = np.r_[levels, 2 * H - levels, H - levels]
    levels = np.sort(np.r_[H, levels[(levels >= -1.0e-9) & (levels < 2.01)]])
    return levels[np.r_[True, np.diff(levels) > 1.0e-8]]


def gather(a, m, d, z):
    U = packet(d, "hex")

    def zs():
        # target rotates into local phase j. include at least one full
        # triangular slice through each small offset of the other two.
        if m == 110:
            for i in range(3):
                for p in U:
                    for q in U:
                        x = z + a.t * (p[0] + p[1] * w + r * (q[0] + w * q[1]))
                        for k in range(3):
                            yield x * r ** (-i) * w**k - a.t
            return
        assert abs(abs(a.L) - 3 * abs(a.t)) < 1.0e-8
        for j in range(6 if m == 18 else 3):
            for p, q in product(U, repeat=2):
                x = z + a.t * (
                    r ** (j + 1) * (p[0] + p[1] * w) + r ** (j + 2) * (q[0] + q[1] * w)
                )
                base = (-1 if m == 18 else 1) ** j * r ** (-j) * x
                for y in range(3):
                    for u in range(3):
                        yield base + a.t * (y + w * u)

    # x, wx, conjugate(x)-delta are equivalent on one lattice.
    def tup(z):
        q = z / a.L
        y = q.imag / w.imag
        x = q.real + 0.5 * y
        return ((round(x * 1.0e8) % 100000000), (round(y * 1.0e8) % 100000000))

    seen = set()
    for x in zs():
        h = min(tup(v * w**i) for v in (x, x.conjugate() - a.D) for i in range(3))
        if h in seen:
            continue
        seen.add(h)
        v = x / a.L
        y = v.imag / w.imag
        x = v.real + 0.5 * y
        yield a.L * (x - round(x) + (y - round(y)) * w)


def search(case):
    m, i, j, N, k, g, cap, budget = case
    tic = monotonic()
    if m == 110:
        q = (40, 110, abs(r - 1) / N, 0.0)
    else:
        q = (220 if m == 18 else 40, 120 if m == 18 else 240, 1 / N, 0.0)
    a = Candidate(q, 0)
    a.cell = extra_levels(a, k, g)
    rng = np.random.default_rng(73777112 + 341 * i + 3 * j)

    def anchors():
        # take inside limits off all axes and off the other supports
        yield from gather(a, m, 0, 1 - 1.0e-6 + 3.71e-7j)
        yield from gather(a, m, 0, (1 + r) / 2 - 1.341e-6 + 3.0e-7j)
        z0 = cosets(a, rng)
        for _ in range(24):
            yield next(z0)
        for t in range(32):
            z = (1 + (r - 1) * rng.random()) * (1 - rng.random() ** 2 / N)
            for z1 in gather(a, m, 1, z):
                yield z1
                if rng.random() < 0.25:
                    yield next(z0)

    try:
        for it, x in enumerate(anchors(), 1):
            a.add(x)
            stop = a.nv > cap
            if stop or it in (1, 3, 9, 27, 54, 108) or it % 150 == 0:
                val = a.solve(budget if stop else 1800)
                if stop or val is False:
                    break
        else:
            val = a.solve(budget)
        rec = [
            *case,
            len(a.cell),
            it,
            a.nv,
            len(a.table),
            val,
            round(monotonic() - tic, 3),
        ]
        if val:
            name = "junction-%d-%d-%d-%d-%d-%.8f.npz" % (m, i, j, k, g, N)
            a.save(name)
            mask = set(a.sol.get_model())
            a.table = {e: int(f in mask) for e, f in a.table.items()}
            a.fresh = lambda: 0
            nv = len(a.table)
            for t in range(256):
                x = a.points + a.L * (rng.random() - 0.5 + w * (rng.random() - 0.5))
                b = a.index(x / a.u).sum() + a.index(a.u * (x + a.D)).sum()
                c = 0
                from match import polygon

                for h in range(3):
                    y = x * w**h + a.t
                    y = y[polygon(y, 0)]
                    c += len(y) - a.index(y).sum()
                if b != c:
                    break
            rec.extend([name, t, int(b), int(c), len(a.table) - nv])
        return rec
    finally:
        a.sol.delete()


def tasks(m0, cap, budget):
    for k, g in ((1, 1), (2, 1), (3, 1), (2, 2), (3, 2), (4, 1), (4, 2), (5, 1)):
        for m in m0:
            for i, j, N in parameters(m):
                yield (m, i, j, N, k, g, cap, budget)


if __name__ == "__main__":
    n, cap, L, *m0 = map(int, sys.argv[1:])
    with Pool(n, maxtasksperchild=2) as p:
        for row in p.imap_unordered(search, list(tasks(m0, cap, L))):
            print(json.dumps(row), flush=True)
