"""Finite auxiliary problems. Replace 1,r,r^2 by h,k+l*w,l+k*w.
Even matching all cosets in this auxiliary plane is only a search heuristic
for the original problem. The cells live in the three rotation layers.
"""

from itertools import combinations
from math import ceil, cos, sin, pi, sqrt
from time import monotonic
import json, sys
from multiprocessing import Pool
from pysat.solvers import Solver


def add(a, b, s=1):
    return (a[0] + s * b[0], a[1] + s * b[1])


def scale(a, m):
    return a[0] * m, a[1] * m


def rot(a):
    x, y = a
    return -y, x - y


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def vertices(h, k, l):
    v = [(h, 0), (k, l), (l, k)]
    for j in range(6):
        v.append(rot(v[j]))
    return v


def poly(v):
    return all(
        det(add(y, x, -1), add(z, y, -1)) > 0
        for x, y, z in zip(v, v[1:] + v[:1], v[2:] + v[:2])
    )


def inside(v, x):
    return all(det(add(y, w, -1), add(x, w, -1)) > 0 for w, y in zip(v, v[1:] + v[:1]))


def domain(v, N, a, b, q):
    pts = [scale(x, N * q) for x in v]
    l = ceil(max(abs(x) for p in pts for x in p) / q) + 1
    # offset (a+b*w)/q must not touch any supporting line
    for i in range(9):
        if det((a, b), add(v[i], v[i - 1], -1)) % q == 0:
            raise ValueError("nongeneric offset")
    return [
        (x, y)
        for x in range(-l, l + 1)
        for y in range(-l, l + 1)
        if inside(pts, (x * q + a, y * q + b))
    ]


def grid(v, N, angle):
    if angle == 110:
        return [add(v[(k + 1) % 9], v[k], -1) for k in range(9)] + [
            add(v[k - 1], v[k], -1) for k in range(9)
        ]
    assert angle == 240
    return v[6:] + v[:6] + v[3:] + v[:3]


def test(args):
    h, k, l, N, angle, w1, w2, budget = args
    t0 = monotonic()
    v = vertices(h, k, l)
    assert poly(v)
    U = grid(v, N, angle)
    pairs = domain(v, N, w1, w2, 1009)
    n = len(pairs)
    if n % 5:
        return [*args, n, "count"]
    loc = {x: 21 * j for j, x in enumerate(pairs)}
    s = Solver(name="cd19")

    def single(r):
        s.add_clause(r)
        for a, b in combinations(r, 2):
            s.add_clause([-a, -b])

    for p, i in loc.items():
        for j in range(3):
            z = i + 19 + j
            for h0 in range(j, 9, 3):
                a = [-z]
                for x in (h0, h0 + 9):
                    if add(p, U[x], -1) in loc:
                        a.append(i + 1 + x)
                    else:
                        s.add_clause([-i - 1 - x])
                single(a)
            for j0 in ((j + 2) % 3, 9 + (j + 1) % 3):
                a = [z]
                for x in range(j0, j0 + 9, 3):
                    y = loc.get(add(p, U[x]))
                    if y is not None:
                        a.append(y + 1 + x)
                single(a)
    s.conf_budget(budget)
    val = s.solve_limited()
    stat = s.accum_stats()
    res = [*args, n, val, stat["conflicts"], round(monotonic() - t0, 3)]
    if val:
        selected = set(s.get_model())
        result = [
            sum(1 << k for k in range(21) if k + 1 + 21 * j in selected)
            for j in range(n)
        ]
        assert sum((b >> 18).bit_count() for b in result) * 5 == 6 * n
        # Independently recount each occupied outgoing and incoming slot.
        for p, i in loc.items():
            for j in range(3):
                z = int(i + j + 19 in selected)
                for g in range(j, 9, 3):
                    assert sum(i + 1 + x in selected for x in (g, g + 9)) == z
                for g in ((j + 2) % 3, 9 + (j + 1) % 3):
                    assert (
                        sum(
                            (loc[add(p, U[x])] + x + 1 in selected)
                            for x in range(g, g + 9, 3)
                            if add(p, U[x]) in loc
                        )
                        == 1 - z
                    )
        name = "aux-" + "-".join(map(str, args)) + ".json"
        with open(name, "w") as f:
            json.dump(result, f)
        res.append(name)
    s.delete()
    return res


def choices(b):
    for h in range(2, b + 1):
        l = 2 * sin(2 * pi / 9) * h / sqrt(3)
        k0 = l / 2 + cos(2 * pi / 9) * h
        for k in range(round(k0) - 1, round(k0) + 2):
            for y in range(round(l) - 1, round(l) + 2):
                if poly(vertices(h, k, y)) and abs(y - l) + abs(k - k0) < 1.05:
                    yield h, k, y


if __name__ == "__main__":
    procs, bound, budget, maxrad = map(int, sys.argv[1:])
    work = []
    for r in [5, 10, 15, 20, 30, 60]:
        for ang in [240, 110]:
            for h, k, l in choices(bound):
                if h * r > maxrad:
                    continue
                for x, y in [(315, 75), (750, 246), (558, 455), (109, 721)]:
                    work.append((h, k, l, r, ang, x, y, budget))
    with Pool(procs, maxtasksperchild=5) as pool:
        for a in pool.imap_unordered(test, work):
            print(json.dumps(a), flush=True)
