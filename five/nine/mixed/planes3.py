"""Exact T3 transfer test. Run with the file emitted by transfer3.cpp."""

from flint import fmpz_poly as P, fmpq_poly as Q
from itertools import combinations
from functools import lru_cache
import numpy as np
from math import isqrt
from collections import Counter
from functools import reduce
from bands import groups, ctx
import sys


# a+b*eta. Operands are either polynomials or small signed integer arrays.
class E:
    def __init__(self, a=0, b=0):
        self.a, self.b = a, b

    def __add__(self, r):
        return E(self.a + r.a, self.b + r.b)

    def __sub__(self, r):
        return E(self.a - r.a, self.b - r.b)

    def __mul__(self, r):
        a, b = self.a, self.b
        return E(a * r.a - b * r.b, (a + b) * r.b + b * r.a)

    def __neg__(self):
        return E(-self.a, -self.b)

    def bar(self):
        return E(self.a + self.b, -self.b)


eta = E(0, 1)
J = E(-1, 2)


# U, the first d-independent complex variable, is nonzero.
# Our H,V satisfy H=(1+J*t)U, V=(1-J*t)U. Translations are rescaled by 12.
def compute(T, d, t):
    n = len(T)
    m = 2 * (d + 1)
    D = T[:, :35].reshape(n, 5, 7)

    def col(u):
        a, b = np.zeros((2, n, m), dtype=np.int64)
        a[:, 2 * u] = b[:, 2 * u + 1] = 1
        return E(a, b)

    U = col(0)
    H = E(1 - t, 2 * t) * U
    V = E(1 + t, -2 * t) * U
    W = []
    for i, r in enumerate([E(1), E(1), E(1), eta, eta.bar()]):
        h, v, a = (E(D[:, i, j : j + 1], D[:, i, j + 1 : j + 2]) for j in [3, 5, 1])
        L = h * H + v * V
        for k in range(1, d + 1):
            L = L + E(6) * a * E((D[:, i, 0:1] == k).astype(np.int64)) * col(k)
        W.append(E(6) * (H + r * V) + J * L)
        if i == 3:
            L3 = L
    B = E(6) * V + L3 - L
    C = W[3] - eta * B
    X = W[2]
    Z = W[0] - B
    y = W[1] - C
    z = E(12) * H - C
    eq = [
        Z - z.bar(),
        X + C.bar() - y,
        E(1 + t, -2 * t) * y.bar() - E(1 - t, 2 * t) * (E(12) * V - B),
    ]
    M = np.stack([s for f in eq for s in (f.a, f.b)], axis=1)
    Vals = np.stack(
        [s for f in [X.bar(), X, y, y.bar(), z, Z, H] for s in (f.a, f.b)], axis=1
    )
    return M, Vals


# Return the real constraint matrix (quadratic) and physical images (linear).
def matrices(T, d):
    M, X = compute(T, d, 0)
    U, V = compute(T, d, 1)
    W, Y = compute(T, d, -1)
    assert ((U - W) % 2 == 0).all() and (V + Y == 2 * X).all()
    return np.stack([M, (U - W) // 2, (U + W) // 2 - M], axis=-1), np.stack(
        [X, V - X], axis=-1
    )


def mat(U):
    return [[P(x) for x in row] for row in U]


def primitive(f):
    if not f:
        return f
    u = f.content()
    return f // (u if f.leading_coefficient() > 0 else -u)


def detfunc(A):
    @lru_cache(None)
    def det(S, J):
        if len(S) == 1:
            return A[S[0]][J[0]]
        if not S:
            return P([1])
        j = J[-1]
        return (
            sum(
                (1 - 2 * ((len(S) + i - 1) % 2))
                * A[k][j]
                * det(S[:i] + S[i + 1 :], J[:-1])
                for i, k in enumerate(S)
                if A[k][j]
            )
            if any(A[k][j] for k in S)
            else P()
        )

    return det


def ob():
    T = P([0, 1])
    a, b = P([1]), P()
    w = 3 * T * T + 1
    for i in range(1, 13):
        a, b = a - 3 * T * b, b + a * T
        if i in [8, 12]:
            w *= b
    return primitive(w)


BAD = ob()


def strip(f):
    if f.degree() <= 0:
        return f
    while True:
        v = f.gcd(BAD)
        if v.degree() <= 0:
            break
        f = f // v
    return primitive(f)


def minor2(U, t=P()):
    A = mat(U)
    for i, j in [
        (0, 1),
        (2, 3),
        (0, 2),
        (0, 3),
        (1, 2),
        (1, 3),
        (4, 5),
        (0, 4),
        (0, 5),
        (1, 4),
        (1, 5),
        (2, 4),
        (2, 5),
        (3, 4),
        (3, 5),
    ]:
        t = t.gcd(A[i][0] * A[j][1] - A[i][1] * A[j][0])
        if t.degree() == 0:
            break
    return strip(t)


def minors(A):
    m = len(A[0])
    det = detfunc(A)
    for k in range(m, 0, -1):
        G = P()
        pivot = None
        for c in combinations(range(m), k):
            for r in combinations(range(6), k):
                f = det(r, c)
                if not f:
                    continue
                G = G.gcd(f)
                if pivot is None:
                    pivot = r, c
                if G.degree() == 0:
                    break
            if G.degree() == 0:
                break
        if pivot is not None:
            return k, strip(G), pivot
    return 0, P([1]), ((), ())


def special(row):
    if not any(row[-4:]):
        return P()
    h = E(*row[-4:-2])
    v = E(*row[-2:])
    a = h + v
    b = J * (h - v)
    assert a.a * b.b == a.b * b.a
    return primitive(P([a.a, b.a]) if b.a else P([a.b, b.b]))


def prep(filename):
    T = np.fromfile(filename, dtype=np.int64, sep=" ").reshape(-1, 39)
    assert len(T) == 589686 and np.abs(T).max() <= 1000
    assert np.isin(T[:, :35:7], [-1, 1, 2]).all()
    bad = (T[:, :35:7] != 1).all(axis=1)
    T[bad, :35:7] = np.where(T[bad, :35:7] == 2, 1, -1)
    return T


def sieve(T):
    d = max(0, int(T[0, :35:7].max()))
    M, X = matrices(T, d)
    for row, U in zip(T.tolist(), M.tolist()):
        if not d:
            f = minor2(U, special(row))
            if f.degree() == 0:
                continue
            if not f:
                g = reduce(lambda x, y: x.gcd(y), (x for b in mat(U) for x in b))
                assert strip(g).degree() == 0
            yield row, 1 if not f else 2, f
            continue
        assert not any(row[-4:])
        r, f, piv = minors(mat(U))
        if r < 2 * d + 2 or f.degree() > 0:
            yield row, r, f


# Cofactor basis, over Q(t) if f=0, otherwise over Q[t]/(f).
def base(A, f):
    m = len(A[0])
    det = detfunc(A)
    for k in range(min(6, m - 1), 0, -1):
        for c in combinations(range(m), k):
            for r in combinations(range(6), k):
                t = det(r, c)
                if not t or (f and not Q(t) % Q(f)):
                    continue
                for j in range(m):
                    if j in c:
                        continue
                    vec = [P()] * m
                    vec[j] = t
                    for i, l in enumerate(c):
                        vec[l] = -det(r, c[:i] + (j,) + c[i + 1 :])
                    g = P()
                    for v in vec:
                        g = g.gcd(v)
                    yield [u // g for u in vec]
                return
    raise ValueError(A)


def ev(f, u):
    return not u or (bool(f) and not Q(u) % Q(f))


def form(X, v):
    res = [sum(a * b for a, b in zip(row, v)) for row in X]
    return [E(x, y) for x, y in zip(res[::2], res[1::2])]


T = P([0, 1])
One = E(P([1]), P())
alpha = One + J * E(T)
beta = One - J * E(T)


def polys(U):
    x, X, y, Y, z, Z, H = U
    return [
        [H],
        [z, x + X - y - Y],
        [y - X, z - Z],
        [y, alpha * (Z - X) + beta * (z - x)],
        [z - x, beta * Y - alpha * y],
    ]


def test(U, f):
    L = [polys(u) for u in U]
    for i, g in enumerate("0ABCD"):
        if all(ev(f, u.a) and ev(f, u.b) for s in L for u in s[i]):
            return g
    return "n"


def equation(F):
    d = max(h[-2] for h in F.to_dict())
    c = min(h[-2] for h in F.to_dict())
    a, b = [One], [One]
    for _ in range(d - c):
        a.append(a[-1] * alpha)
        b.append(b[-1] * beta)
    ss = []
    for m, v in F.to_dict().items():
        mon = tuple(i for i, h in enumerate(m[:6]) for _ in range(h))
        assert len(mon) == 4
        ss.append((mon, a[m[-2] - c] * b[d - m[-2]] * E(int(v))))

    def val(U):
        L = {}
        ans = E(P(), P())
        for mon, c in ss:
            if mon not in L:
                L[mon] = reduce(lambda x, y: x * y, (U[k] for k in mon))
            ans = ans + c * L[mon]
        return ans

    return val


def test1(u, f):
    for i, eqn in enumerate(EQ):
        a = eqn(u)
        f = strip(f.gcd(a.a).gcd(a.b))
        if f.degree() == 0:
            return i, f
    return len(EQ), f


# Interpolation in the two real kernel coefficients. Each output row
# gives a binary quartic, including zeros in deficient degrees.
def g2(U):
    B = []
    C = [[x + E(t) * y for x, y in zip(*U)] for t in range(-2, 3)]
    for f in EQ:
        v = [f(a) for a in C]
        for a, b, c, d, e in [[getattr(x, w) for x in v] for w in ["a", "b"]]:
            # 24 [constant, linear, quadratic, cubic, quartic]
            z = e + a - 4 * (b + d) + 6 * c
            B.append(
                [
                    24 * c,
                    16 * (d - b) - 2 * (e - a),
                    12 * (d + b - 2 * c) - z,
                    2 * (e - a - 2 * (d - b)),
                    z,
                ]
            )
    return B


def roots(U):
    L = [polys(u) for u in U]
    for i, c in enumerate("0ABCD"):
        A = [(a.a, b.a) for a, b in zip(L[0][i], L[1][i])] + [
            (a.b, b.b) for a, b in zip(L[0][i], L[1][i])
        ]
        G = reduce(
            lambda x, y: x.gcd(y),
            (a * d - b * e for (a, b), (e, d) in combinations(A, 2)),
        )
        if not G:
            a, b = next((a, b) for a, b in A if a or b)
            d = a.gcd(b)
            yield c, (a // d, b // d)


def wd(U):
    B = [[x.a for x in u] + [x.b for x in u] for u in U]
    G = reduce(
        lambda x, y: x.gcd(y),
        (a * d - b * e for (a, b), (e, d) in combinations(zip(*B), 2)),
    )
    return strip(G)


def divide(v, L):
    a, b = L
    if not a:
        assert v[0] == 0
        return [f // b for f in v[1:]]
    v = v[:]
    for i in range(len(v) - 1):
        z = v[i] // a
        assert z * a == v[i]
        v[i + 1] -= z * b
        v[i] = z
    assert not v[-1]
    return v[:-1]


def prove2(U):
    assert wd(U).degree() == 0
    L = list(roots(U))
    A = g2(U)
    for c, h in L:
        A = [divide(v, h) for v in A]
    m = len(A[0])
    B = [row for row in A if any(row)]
    g = P()
    for k in range(2):
        det = detfunc(B)
        for r in combinations(range(len(B)), m):
            g = g.gcd(det(r, tuple(range(m))))
            if strip(g).degree() == 0:
                return True
        print("increase degree", m, strip(g))
        B = [u + [P()] for u in B] + [[P()] + u for u in B]
        m += 1
    return False


def resolve(row, degree, G):
    d = max(0, max(row[:35:7]))
    M, X = matrices(np.array(row, dtype=np.int64).reshape(1, 39), d)
    A, W = mat(M[0].tolist()), mat(X[0].tolist())
    if G.degree() <= 0:
        factors = [P()]
        assert degree < 2 * (d + 1) and not any(row[-4:])
    else:
        assert degree == 2 * (d + 1)
        factors = [h for h, e in G.factor()[1]]
    for f in factors:
        assert f.degree() <= 2
        if f.degree() == 2:
            delta = int(f[1] ** 2 - 4 * f[0] * f[2])
            if delta < 0:
                stats["nonreal"] += 1
                continue
            assert isqrt(delta) ** 2 != delta
        B = list(base(A, f))
        if not f:
            assert len(B) == 2 * (d + 1) - degree
        assert all(ev(f, sum(a * b for a, b in zip(u, b))) for u in B for b in A)
        U = [form(W, b) for b in B]
        result = test(U, f)
        stats[(result, len(U), f.degree())] += 1
        if result != "n":
            continue
        if len(U) == 1:
            i, v = test1(U[0], f)
            assert v.degree() == 0
            singles[f.degree(), i] += 1
        else:
            assert len(U) == 2 and not f and prove2(U)
            pairs[len(list(roots(U)))] += 1


def check(filename):
    global EQ, stats, singles, pairs
    stats, singles, pairs = Counter(), Counter(), Counter()
    off, _, _, _, det, step = groups(3)
    x, X, y, Y, z, Z, q, _ = ctx.gens()
    assert off[0] == -3 * q * (-X + Z + y) ** 2 and off[3] == -3 * (-Y + x - z) ** 2
    EQ = [equation(g) for b in [det, step] for g in b if g]
    T = prep(filename)
    print("input", len(T), "excluded parameter polynomial", BAD, flush=True)
    L = T[:, :35:7].max(axis=1)
    for d in [-1, 1, 2]:
        U = T[L == d]
        c = Counter()
        for i in range(0, len(U), 4000):
            for row, r, f in sieve(U[i : i + 4000]):
                c[r, f.degree()] += 1
                resolve(row, r, f)
        print(
            "free centres",
            max(d, 0),
            "total",
            len(U),
            "passed by (generic rank, degree)",
            sorted(c.items()),
            flush=True,
        )
    print(
        "class, dimension, exception degree",
        *sorted(stats.items(), key=lambda v: str(v[0])),
    )
    print("lines using extra equations", sorted(singles.items()))
    print("planes using extra equations", sorted(pairs.items()))
    assert sum(singles.values()) == 232 and sum(pairs.values()) == 16
    print("all covered")


if __name__ == "__main__":
    check(sys.argv[1])
