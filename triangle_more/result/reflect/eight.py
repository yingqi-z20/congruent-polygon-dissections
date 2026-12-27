"""Generate the linear data over F_7 used by eight.cpp. Standard library only."""

import sys
from itertools import product

if not __debug__:
    raise SystemExit("Use assertions")

profiles = [((0, 0, 1, 1), (0, 2, 3)), ((0, 1, 1, 4), (0, 3, 6))]


def transpose(M):
    return list(map(list, zip(*M)))


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def product_m(M, N):
    return [[sum(x * y for x, y in zip(r, s)) % 7 for s in transpose(N)] for r in M]


def lin(A):
    """Reduced rows and row operations. Entries modulo 7."""
    m, n = len(A), len(A[0])
    A = [[x % 7 for x in r] + e for r, e in zip(A, eye(m))]
    p = []
    for j in range(n):
        k = len(p)
        i = next((i for i in range(k, m) if A[i][j]), None)
        if i is None:
            continue
        A[k], A[i] = A[i], A[k]
        d = pow(A[k][j], -1, 7)
        A[k] = [x * d % 7 for x in A[k]]
        for i in range(m):
            if i != k:
                A[i] = [(x - A[i][j] * y) % 7 for x, y in zip(A[i], A[k])]
        p.append(j)
    return p, [r[:n] for r in A], [r[n:] for r in A]


def ker(A):
    p, U, _ = lin(A)
    n = len(A[0])
    for f in range(n):
        if f not in p:
            v = eye(n)[f]
            for i, j in enumerate(p):
                v[j] = -U[i][f] % 7
            yield v


def mul(h, k):
    return ((h % 8 + (-1) ** (h // 8) * (k % 8)) % 8) + 8 * ((h // 8) ^ (k // 8))


def prod(z, w):
    a, b = z
    c, d = w
    return ((a * c - b * d) % 7, (a * d + b * c) % 7)


def projection(d):
    """Rows recording the real coordinate of the action of h."""
    r = (1, 0)
    powers = []
    for i in range(8):
        powers.append(r)
        r = prod(r, (d, d))
    assert len(set(powers)) == 8 and r == (1, 0)
    return [[x, -y % 7] for x, y in powers] + [[x, y] for x, y in powers]


def produce(case, d):
    t, u = profiles[case]
    g = list(t[1:]) + [8 + k for k in u[1:]]
    H = [[mul(i, j) for i in range(16)] for j in g]
    M = [
        [(I.count(j)) for j in range(16)]
        for I in zip(list(range(16)), [mul(h, 8) for h in range(16)], *H)
    ]
    p, _, Q = lin(M)
    assert len(p) == 11
    R = [[0] * 16 for _ in M]
    for i, j in enumerate(p):
        R[j] = Q[i]
    assert product_m(product_m(M, R), M) == [[x % 7 for x in r] for r in M]
    L = list(ker(transpose(M)))
    # The column U_0 below is 7 M^{-1} e_0. Verify it over Z.
    coeff = [5, -4, 4, -1, -2, 3, -3, -1]
    W = []
    for h in range(8):
        for s in (1, -1):
            v = [coeff[(s * (i - h)) % 8] for i in range(8)]
            w = v + [coeff[(-s * (i - h)) % 8] for i in range(8)]
            if all(
                sum(x * y for x, y in zip(r, w)) == 7 * (i % 8 == h)
                for i, r in enumerate(M)
            ):
                W.append([x % 7 for x in w])
                break
        else:
            raise AssertionError("incorrect column")
    p, _, _ = lin(transpose(W))
    assert len(p) == 3
    Ws = [W[i] for i in p]
    Y = Ws + list(ker(M))
    p, _, _ = lin(transpose(Y))
    K = transpose([Y[i] for i in p])
    assert len(p) == 5 and p[:3] == [0, 1, 2]
    F = projection(d)
    T = []
    for l, w in product(L, Ws):
        T.append(
            [
                sum(l[h] * F[h][b] * w[H[i][h]] for h in range(16)) % 7
                for b, i in product(range(2), range(5))
            ]
        )
    # The marked rotation is rho. Send the t satisfying t=rho bar(t)
    # into F_49 and compare real coordinates.
    j = g.index(1)
    r = [0] * 10
    r[j] = (1 - d) % 7
    r[5 + j] = -d % 7
    T.append(r)
    B = list(ker(T))
    print("case", case, "d", d, "free", len(B), file=sys.stderr)
    print(case, d, len(B))
    for A in (R, L, K, H, F, B):
        for row in A:
            print(*row)


if __name__ == "__main__":
    for c, d in product(range(2), (2, -2)):
        produce(c, d)
