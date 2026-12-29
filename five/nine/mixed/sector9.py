"""Replay a geometric certificate for m=9, c=0 and SP=P.
Only the standard library, integer operations, and no external solvers.
Usage: python3 -B sector9.py
"""

from itertools import combinations
from functools import lru_cache
from pathlib import Path
from math import isqrt
import gzip
import json


def check(x):
    if not x:
        raise ArithmeticError("certificate check failed")


# q=2 cos(40 deg). Represent Z[q] on the basis 1,q,q^2.
zero = 0, 0, 0
one = 1, 0, 0
q = 0, 1, 0


def add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2])


def mul(x, y):
    a, b, c = x
    l, m, n = y
    s = b * n + c * m
    t = c * n
    return a * l - s, a * m + b * l + 3 * s - t, a * n + b * m + c * l + 3 * t


def scale(k, x):
    return (k * x[0], k * x[1], k * x[2])


def trigs(a, b):
    t = [a, b]
    for _ in range(8):
        t.append(add(mul(q, t[-1]), scale(-1, t[-2])))
    check(t.pop() == a)
    return t


C = trigs((2, 0, 0), q)  # twice cosine
S = trigs(zero, one)  # sine divided by sin(40)
D = 1 << 104


def cubic(k):
    return k**3 - 3 * k * D**2 + D**3


L = 3 * D // 2
U = 8 * D // 5
check(cubic(L) < 0 < cubic(U))
while U - L > 1:
    m = (L + U) // 2
    if cubic(m) > 0:
        U = m
    else:
        L = m


# Endpoints are integers scaled by D.
def bounds(v):
    a, b, c = v
    lo = a * D + b * (L if b >= 0 else U) + c * (L if c >= 0 else U) ** 2 // D
    hi = a * D + b * (U if b >= 0 else L) + c * (U if c >= 0 else L) ** 2 // D + 1
    return lo, hi


def prod(u, v):
    p = [x * y for x in u for y in v]
    return min(p) // D, max(p) // D + 1


def linear(terms):
    lo = hi = 0
    for a, (l, h) in terms:
        lo += a * (l if a >= 0 else h)
        hi += a * (h if a >= 0 else l)
    return lo, hi


ss = (isqrt(4 * D * D - U**2), isqrt(4 * D * D - L**2) + 1)
cos2 = list(map(bounds, C))
sin2 = [prod(ss, bounds(x)) for x in S]


def weight(step):
    check(0 < step < 9)
    return S[(9 - step) // 2 if step % 2 else step // 2]


# Positive dependences among a subset of the 18 outward normals at multiples of 20 degrees.
@lru_cache(None)
def circuits(set0):
    ans = [((i, one), (i + 9, one)) for i in set0 if i + 9 in set0]
    for a, b, c in combinations(set0, 3):
        if max(b - a, c - b, 18 + a - c) < 9:
            ans.append(
                ((a, weight(c - b)), (b, weight(18 + a - c)), (c, weight(b - a)))
            )
    return ans


def weak_ok(faces):
    for row in circuits(tuple(sorted(faces))):
        x = zero
        for j, w in row:
            x = add(x, mul(w, faces[j]))
        check(x == zero or bounds(x)[0] > 0)


def strict_ok(faces):
    for row in circuits(tuple(sorted(faces))):
        a = 0
        for j, w in row:
            b = faces[j]
            u, v = bounds(w)
            check(u > 0)
            a += b * (u if b >= 0 else v)
        check(a > 0)


# A node has 12 incident binary edge variables.
# Incoming pairs occupy bits 0,1; 2,3; 4,5. Outgoing triples are 6..8 and 9..11.
config = [(1 << (6 + j)) | (1 << (9 + k)) for j in range(3) for k in range(3)]
config += [sum(1 << (2 * j + ((h >> j) & 1)) for j in range(3)) for h in range(8)]


def move(i, k):
    if k < 6:
        s = k % 2
        return (i + 1 - 2 * s) % 3, 6 + 3 * s + k // 2, i + 3 * (k // 2) + 9 * s, -1
    s = (k - 6) // 3
    layer = (i - 1 + 2 * s) % 3
    return layer, 2 * (k % 3) + s, layer + 3 * (k % 3) + 9 * s, 1


for i in range(3):
    for k in range(12):
        j, l, h, d = move(i, k)
        check(move(j, l) == (i, k, h, -d))


class Proof:
    def __init__(self, tree):
        i, v = tree
        check(0 <= i < 3)
        off = [0] * 18
        self.obs = set()
        self.cone = True
        self.n = len(v)

        def visit(i, back):
            g, a, b = v.pop()
            check(a == back and -2 <= g < 9 and 0 <= b < 4096)
            states = ([0] if g != -2 else []) + (config if g < 0 else [])
            if g != -1:
                self.obs.add((g, tuple(off)))
                if g not in (-2, 0, 8):
                    self.cone = False
            for k in range(12):
                if b >> k & 1:
                    j, l, h, d = move(i, k)
                    off[h] += d
                    choices = visit(j, l)
                    off[h] -= d
                    states = [s for s in states if (s >> k) & 1 in choices]
            if back == -1:
                check(not states)
            return {(s >> back) & 1 for s in states} if back != -1 else set()

        visit(i, -1)
        check(not v and self.obs)
        self.queries = set()
        self.normals = []
        for g, v in sorted(self.obs):
            a = 1 if g == -2 else -1
            for j in range(9) if g == -2 else [g]:
                k = (2 * j + 1 + (9 if a < 0 else 0)) % 18
                # normal -r^(j-4); compare twice the projection at the test point.
                x = linear(
                    (a * (v[h] + v[h + 9]), cos2[(4 - j + h) % 9]) for h in range(9)
                )
                y = linear(
                    (a * (v[h + 9] - v[h]), sin2[(4 - j + h) % 9]) for h in range(9)
                )
                base = linear([(-a, cos2[4])])[0]
                self.normals.append((k, x, y, base))

    def strong(self, x, y):
        if (x, y) in self.queries:
            return
        self.queries.add((x, y))
        faces = {}
        for j, u, v, c in self.normals:
            d = c * H + x * u[int(x < 0)] + y * v[int(y < 0)]
            if j not in faces or d < faces[j]:
                faces[j] = d
        strict_ok(faces)

    def weak(self, ts, den):
        # t=sum(ts[k]*r^k)/den; the sum is sparse. Exact algebraic signs.
        check(self.cone and den > 0)
        faces = {}
        for g, v in self.obs:
            a = 1 if g == -2 else -1
            for j in range(9) if g == -2 else [g]:
                k = (2 * j + 1 + (9 if a < 0 else 0)) % 18
                rhs = scale(-a * den, C[4])
                for h, n in enumerate(v):
                    if n:
                        for s, d in ts.items():
                            l = 4 - j + h + (s if h < 9 else -s)
                            rhs = add(rhs, scale(a * n * d, C[l % 9]))
                if k not in faces:
                    faces[k] = rhs
                else:
                    diff = add(rhs, scale(-1, faces[k]))
                    if diff != zero:
                        l, u = bounds(diff)
                        check(l > 0 or u < 0)
                        if u < 0:
                            faces[k] = rhs
        weak_ok(faces)


H = 1 << 26


def vertex(k, s, r):
    check(s * r % H == 0 and 0 <= k < 4)
    x, y = r, s * r // H
    for _ in range(k):
        x, y = -y, x
    return x, y


def cover(rects):
    for k in range(4):
        slabs = [r[1:] for r in rects if r[0] == k]
        cuts = sorted(set([-H, H] + [j for a, b, c, d in slabs for j in (a, b)]))
        for u, v in zip(cuts, cuts[1:]):
            pos = 0
            for a, b in sorted((c, d) for x, y, c, d in slabs if x <= u < v <= y):
                check(a <= pos)
                pos = max(b, pos)
            check(pos >= H)


def verify():
    path = Path(__file__).with_name("sector9.json.gz")
    trees, normal, special = json.loads(gzip.decompress(path.read_bytes()))
    pp = list(map(Proof, trees))
    rects = []
    for i, k, a, b, c, d in normal:
        check(0 <= i < len(pp) and 0 <= k < 4 and -H <= a < b <= H and 0 <= c < d <= H)
        for s in (a, b):
            for r in (c, d):
                if r:
                    pp[i].strong(*vertex(k, s, r))
                else:
                    check(pp[i].cone)
        rects.append((k, a, b, c, d))
    print(
        "ordinary",
        len(pp),
        "trees",
        sum(t.n for t in pp),
        "nodes",
        len(rects),
        "boxes",
        sum(len(t.queries) for t in pp),
        "strict corners",
        flush=True,
    )
    check(len(special) == 6)
    for i, (k, a, b, r, ts, den) in enumerate(
        [
            (1, 11 * H // 32, 25 * H // 64, H // 4, {1: 2, 0: -2}, 5),
            (3, -5 * H // 8, -9 * H // 16, H // 4, {6: 1}, 3),
            (3, -H // 64, H // 16, H // 2, {6: 1, 3: -1}, 3),
        ]
    ):
        # t lies strictly between the two rays, beyond the outer side.
        x = linear((d, cos2[j]) for j, d in ts.items())
        y = linear((d, sin2[j]) for j, d in ts.items())
        h = 1 if k == 1 else -1
        check(linear([(h * H, y)])[0] > 2 * D * r * den)
        check(linear([(-h * H, x), (-h * a, y)])[0] > 0)
        check(linear([(h * H, x), (h * b, y)])[0] > 0)
        for j, s in enumerate((a, b)):
            t = Proof(special[2 * i + j])
            t.strong(*vertex(k, s, r))
            t.weak(ts, den)
            print(
                "ray",
                110 if i == 0 else 240 if i == 1 else 270,
                "side",
                j,
                "nodes",
                t.n,
            )
        rects.append((k, a, b, 0, r))
    cover(rects)
    print("closed squares covered except for the three indicated rays")


if __name__ == "__main__":
    verify()
