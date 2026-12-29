"""Integer-only replay of a partial cover of the t parameter plane for
u=-r, c=0, SP=P. The open boxes are not asserted to contain solutions.
"""

from itertools import product
from pathlib import Path
from math import isqrt
import gzip
import json
import sys
from sector9 import check, config, H, linear, cos2, sin2, Proof


def move(i, k):
    if k < 6:
        s = k % 2
        j = (i + 1 - 2 * s) % 6
        a = i
        h = k // 2
        b = 6 + 3 * s + h
        eps = -1
    else:
        s = (k - 6) // 3
        j = (i - 1 + 2 * s) % 6
        a = j
        h = k % 3
        b = 2 * h + s
        eps = 1
    return j, b, a % 3 + 3 * h + 9 * s, eps * (-1) ** a


for i, k in product(range(6), range(12)):
    j, b, u, d = move(i, k)
    check(move(j, b) == (i, k, u, -d))


class SixLayers(Proof):
    def __init__(self, tree):
        i, v = tree
        check(0 <= i < 6)
        off = [0] * 18
        obs = set()
        self.n = len(v)

        def visit(i, back):
            g, a, b = v.pop()
            check(a == back and -2 <= g < 9 and 0 <= b < 4096)
            states = ([0] if g != -2 else []) + (config if g < 0 else [])
            if g != -1:
                obs.add((g, i % 2, tuple(off)))
            for k in range(12):
                if b >> k & 1:
                    j, l, h, d = move(i, k)
                    off[h] += d
                    choices = visit(j, l)
                    off[h] -= d
                    states = [s for s in states if (s >> k) & 1 in choices]
            if back == -1:
                check(not states)
                return set()
            return {(s >> back) & 1 for s in states}

        visit(i, -1)
        check(not v and obs)
        self.queries = set()
        planes = set()
        for g, m, e in obs:
            a = 1 if g == -2 else -1
            sig = a * (-1) ** m
            for j in range(9) if g == -2 else [g]:
                k = (2 * j + 1 + (9 if sig < 0 else 0)) % 18
                x = linear(
                    (sig * (e[h] + e[h + 9]), cos2[(4 - j + h) % 9]) for h in range(9)
                )
                y = linear(
                    (sig * (e[h + 9] - e[h]), sin2[(4 - j + h) % 9]) for h in range(9)
                )
                c = linear([(-a, cos2[4])])[0]
                planes.add((k, x, y, c))
        self.normals = sorted(planes)


def hull(points):
    a = sorted(points)
    check(len(a) >= 4)

    def lower(seq):
        L = []
        for x, y in seq:
            while len(L) >= 2:
                u, v = L[-2]
                h, k = L[-1]
                if (h - u) * (y - v) > (k - v) * (x - u):
                    break
                L.pop()
            L.append((x, y))
        return L[:-1]

    return lower(a) + lower(reversed(a))


def read(path):
    k, trees, idx = json.loads(gzip.decompress(Path(path).read_bytes()))
    check(2 <= k <= 26)
    n = 1 << k
    scale = H // n
    it = iter(idx)
    tests = [set() for _ in trees]
    rem = []

    def rec(x, y, d):
        a = next(it)
        if a == -3:
            check(d >= 2)
            h = d // 2
            for u, v in product((-h, h), repeat=2):
                rec(x + u, y + v, h)
        elif a == -2:
            check(max(0, abs(x) - d) ** 2 + max(0, abs(y) - d) ** 2 > n * n)
        elif a == -1:
            check(abs(y) > d)
            rem.append((x, y, d))
        else:
            check(0 <= a < len(trees))
            tests[a].update(
                ((x + u) * scale, (y + v) * scale)
                for u, v in product((-d, d), repeat=2)
            )

    rec(0, 0, n)
    check(next(it, "end") == "end")
    total = cases = 0
    for i, (t, pts) in enumerate(zip(trees, tests)):
        q = SixLayers(t)
        total += q.n
        for x, y in hull(pts):
            q.strong(x, y)
            cases += 1
    print(
        "verified",
        len(trees),
        "trees",
        total,
        "nodes",
        cases,
        "test points",
        len(idx),
        "quadtree nodes",
    )
    return n, rem


def info(n, rem):
    print("remaining", len(rem), "dyadic squares with coordinates in units of 1 /", n)
    print("total area <=", 4 * sum(t * t for _, _, t in rem), "/", n * n)
    d = 10**6
    for s in [-1, 1]:
        q = [(x, y, t) for x, y, t in rem if s * y > 0]
        check(q)
        mi = {}
        ma = {}
        for name, pairs in [
            ("x", [(x - t, x + t) for x, y, t in q]),
            ("y", [(y - t, y + t) for x, y, t in q]),
        ]:
            mi[name] = min(l for l, r in pairs)
            ma[name] = max(r for l, r in pairs)
        print(
            "sign",
            s,
            "count",
            len(q),
            "x",
            mi["x"],
            ma["x"],
            "y",
            mi["y"],
            ma["y"],
            "scale",
            n,
        )
        small = min(max(abs(x) - t, 0) ** 2 + max(abs(y) - t, 0) ** 2 for x, y, t in q)
        big = max((abs(x) + t) ** 2 + (abs(y) + t) ** 2 for x, y, t in q)
        check(all(abs(y) > t for x, y, t in q))
        ratios = [
            d * (x + u) // abs(y + v)
            for x, y, t in q
            for u, v in product([-t, t], repeat=2)
        ]
        print(
            "norm",
            isqrt(small * d * d) // n,
            1 + isqrt(big * d * d) // n,
            "x/abs(y)",
            min(ratios),
            max(ratios) + 1,
            "scale",
            d,
        )


if __name__ == "__main__":
    path = (
        sys.argv[1]
        if len(sys.argv) > 1
        else Path(__file__).with_name("sector18.json.gz")
    )
    info(*read(path))
