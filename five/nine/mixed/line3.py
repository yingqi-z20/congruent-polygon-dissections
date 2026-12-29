"""Endpoint and line recurrences for centred, coaxial m=9 and m=18.
Standard library. Work modulo (r-1)^l for l=4 or 6.
"""

from functools import lru_cache
from itertools import product
from math import comb, gcd, lcm
from fractions import Fraction


def check(x):
    if not x:
        raise ArithmeticError("coaxial quotient")


def add(x, y):
    return tuple((a + b) % 3 for a, b in zip(x, y))


def scale(s, x):
    return tuple((s * a) % 3 for a in x)


def sub(x, y):
    return add(x, scale(-1, y))


@lru_cache(None)
def unit(j, l):
    return tuple(comb(j % 9, h) % 3 for h in range(l))


@lru_cache(None)
def conj(x):
    # replace r-1 by r^-1-1
    l = len(x)
    y = (0,) * l
    e = unit(0, l)
    for a in x:
        y = add(y, scale(a, e))
        e = sub(mul(e, unit(-1, l)), e)
    return y


def mul(x, y):
    return tuple(sum(x[j] * y[k - j] for j in range(k + 1)) % 3 for k in range(len(x)))


def rank(M, p):
    a = [row[:] for row in M]
    j = 0
    for i in range(len(M[0])):
        for k in range(j, len(M)):
            if a[k][i] % p:
                break
        else:
            continue
        a[j], a[k] = a[k], a[j]
        h = pow(a[j][i], -1, p)
        for k in range(j + 1, len(M)):
            f = a[k][i] * h % p
            if f:
                a[k] = [(x - f * y) % p for x, y in zip(a[k], a[j])]
        j += 1
    return j


def rational(A, b):
    a = [list(map(Fraction, row + [v])) for row, v in zip(A, b)]
    n = len(a)
    for j in range(n):
        k = next(k for k in range(j, n) if a[k][j])
        a[j], a[k] = a[k], a[j]
        r = a[j]
        r[j:] = [x / r[j] for x in r[j:]]
        for k, row in enumerate(a):
            if k != j and row[j]:
                row[j:] = [x - row[j] * y for x, y in zip(row[j:], r[j:])]
    y = [v[-1] for v in a]
    D = lcm(*(v.denominator for v in y))
    f = [int(z * D) for z in y]
    check(
        gcd(D, *f) == 1
        and all(sum(x * t for x, t in zip(row, f)) == v * D for row, v in zip(A, b))
    )
    return D, f


def run(m, k, edge):
    n = m // 3
    u = 1 if n == 3 else -1
    l = 4 if edge or k % 3 else 6
    O = list(product(range(3), repeat=l))
    v = unit(k, l)
    if edge:
        v = sub(unit(k + 1, l), v)
    zero = (0,) * l
    h = sub(v, conj(v))
    check(mul(sub(unit(0, l), unit(3, l)), h) == zero)

    def hrow(i):
        y = scale(-(u**i), unit(i, l))
        return [mul(mul(y, v), unit(j, l)) for j in (0, 3, 6)], mul(y, h)

    rows = list(map(hrow, range(n)))

    def mat(z, p, a):
        def X(x):
            return pow(a, sum(b * c for b, c in zip(z, x)) % 3, p)

        A = [[0] * n for _ in rows]
        for i, (v0, d) in enumerate(rows):
            A[i][i] = sum(X(x) for x in v0) % p
            A[i][(i + 1) % n] = 1
            A[i][i - 1] = X(d)
        return X, A

    # A nonsingular reduction of every character block suffices.
    p = 97
    a = next(t for t in range(2, p) if pow(t, 3, p) == 1)
    check(all(rank(mat(z, p, a)[1], p) == n for z in O))
    # residue of N in the real subspace, with valuation at least 2 or 3
    bad = [y for y in O if y == conj(y) and y != zero and not any(y[: 2 + edge])]
    b0 = len(bad)
    survivors = []
    for p in [7] if l == 6 else []:
        if not bad:
            break
        a = next(t for t in range(2, p) if pow(t, 3, p) == 1)
        for z in O:
            X, A = mat(z, p, a)
            r = rank(A, p)
            if r == n:
                continue

            def holds(y):
                q = mul(unit(1, l), y)
                E = [(X(scale(s, y)) - X(scale(s, q))) for s in (1, u)]
                aug = [row + [row[i] * E[i % 2]] for i, row in enumerate(A)]
                return rank(aug, p) == r

            bad = [y for y in bad if holds(y)]
            if not bad:
                break
        survivors.append((p, len(bad)))

    # Quotient by the vertical line. Map x to x+conj(x).
    def project(x):
        return add(x, conj(x))

    B = sorted(set(map(project, O)))
    size = len(B)
    check(size == 3 ** (l // 2))
    check(not bad or (not edge and l == 4 and m == 18))
    Ds = []
    for residue in [zero] + bad:
        M = [[0] * (size * n) for _ in range(size * n)]
        b = [0] * (size * n)
        for i, (tr, d) in enumerate(rows):
            for j, y in enumerate(B):

                def idx(h, z):
                    return (h % n) * size + B.index(sub(y, project(z)))

                a = i * size + j
                M[a][idx(i + 1, zero)] += 1
                M[a][idx(i - 1, d)] += 1
                for z in tr:
                    M[a][idx(i, z)] += 1
                    if y == project(add(z, scale(u**i, mul(unit(4, l), residue)))):
                        b[a] += u**i
        D, f = rational(M, b)
        Ds.append(D)
    print(
        m,
        k,
        edge,
        "modulus",
        l,
        "characters",
        len(O),
        "N residues",
        b0,
        survivors,
        "line classes",
        size,
        "D",
        Ds,
        flush=True,
    )
    return Ds


if __name__ == "__main__":
    for m, k, b in [(9, 6, 0), (9, 0, 1)] + [
        (18, k, b) for b in range(2) for k in range(1 - b, 9)
    ]:
        run(m, k, b)
