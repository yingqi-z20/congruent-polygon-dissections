"""Determinants for the two angular patterns with a half-turn pair."""

from collections import Counter
from itertools import product, permutations
from functools import cache

rot = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
neg = lambda v: tuple(-t for t in v)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def e(i, j):
    return (0, 0) * i + rot[j % 6] + (0, 0) * (3 - i)


def term(ty, i, j):
    for d, f in product([0, 1], repeat=2):
        h = i + 3 * d
        k = j + 3 * f
        sg = (-1) ** (d + f)
        base = neg(add(e(0, h), e(1, k)))
        if ty == 2:
            t = (h - k) % 6
            if t in [1, 3, 5]:
                yield sg * (-1 if t == 3 else 1), add(base, add(e(2, h), e(3, k)))
            if t in [1, 5]:
                yield -2 * sg, base
        elif ty == 4:
            if h == k:
                yield sg, add(base, e(2, h))
            for a, b in product([1, -1], repeat=2):
                if (h + a + b - k) % 6 == 0:
                    yield -sg, add(base, neg(e(3, h + a)))


def det(ty):
    out = Counter()
    for p in permutations(range(3)):
        sg = 1 if (p[1] - p[0]) % 3 == 1 else -1
        for (a, x), (b, y), (c, z) in product(*[term(ty, i, p[i]) for i in range(3)]):
            out[add(add(x, y), z)] += sg * a * b * c
    return {u: k for u, k in out.items() if k}


from math import gcd


# A pair of signed integer rows is twice the coefficients of 1 and sqrt(-3).
# Column order a0,a1,b0,b1,z0,z1.  Last two terms use z and conjugate(z).
def split(v):
    a = [0] * 6
    b = [0] * 6
    for j in range(4):
        i = j * 2 if j < 3 else 4
        h, k = v[2 * j : 2 * j + 2]
        t = -1 if j == 3 else 1
        a[i] += 2 * h + k
        a[i + 1] -= 3 * k * t
        b[i] += k
        b[i + 1] += (2 * h + k) * t
    return tuple(a), tuple(b)


def clean(v):
    g = gcd(*v)
    if not g:
        return ()
    if next(x for x in v if x) < 0:
        g = -g
    return tuple(x // g for x in v)


def elim(row, m, j):
    if not row[j]:
        return row
    return clean([a * m[j] - b * row[j] for a, b in zip(row, m)])


def pivot(v):
    return next(i for i in range(6) if v[i])


def addrow(A, row):
    for v in A:
        if not row:
            return A
        row = elim(row, v, pivot(v))
    if not row or not any(row):
        return A
    row = clean(row)
    j = pivot(row)
    return tuple(sorted([elim(v, row, j) for v in A] + [row], key=pivot))


def join(A, B):
    for v in B:
        A = addrow(A, v)
    return A


def representative(A):
    R = [list(map(int, v)) for v in A]
    ns = [pivot(v) for v in R]
    q = 1
    for v, j in zip(R, ns):
        q *= v[j]
    return [
        tuple(
            q
            if i == j
            else (-v[ns.index(i)][j] * q // v[ns.index(i)][i] if i in ns else 0)
            for i in range(6)
        )
        for v in [R]
        for j in range(6)
        if j not in ns
    ]


def dp(v, w):
    return sum(x * y for x, y in zip(v, w))


# Terms of equal exponent on the entire current subspace are combined.
def classes(P, K):
    B = representative(P)
    out = {}
    for k, (w, t) in enumerate(K):
        q = tuple(dp(r, w[0]) for r in B) + tuple(dp(r, w[1]) for r in B)
        if q not in out:
            out[q] = [k, t]
        else:
            out[q][1] += t
    return {j: t for j, t in out.values() if t}


# A list of rational subspaces represented by equations. Retain maximal spaces.
def minimal(W):
    out = []
    for B in sorted(set(W), key=lambda x: (len(x), x)):
        if not any(len(A) < len(B) and join(B, A) == B for A in out):
            out.append(B)
    return out


def solve(D):
    K = [(split(v), s) for v, s in sorted(D.items(), key=lambda v: -abs(v[1]))]
    count = Counter()
    final = []

    @cache
    def pair(i, j):
        return tuple(
            tuple(x - y for x, y in zip(a, b)) for a, b in zip(K[i][0], K[j][0])
        )

    @cache
    def go(A):
        count[len(A)] += 1
        if any(len(B) <= len(A) and join(A, B) == A for B in final):
            return
        C = classes(A, K)
        if not C:
            final.append(A)
            return
        i = max(C, key=lambda a: abs(C[a]))
        S = minimal(join(A, pair(i, j)) for j in C if C[i] * C[j] < 0)
        for B in S:
            go(B)

    go(())
    print("nodes", sum(count.values()), "unpruned leaves", len(final))
    return minimal(final)
