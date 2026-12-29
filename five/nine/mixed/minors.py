"""Homogeneous multiplication matrices with integer-polynomial coefficients.

Find exact minors up to sign. Modular pivots are only used as a suggestion.
"""

from collections import defaultdict
from flint import fmpz_poly as P, nmod_mat
from itertools import combinations_with_replacement
from random import Random


def mono(n, d):
    for h in combinations_with_replacement(range(n), d):
        yield tuple(h.count(j) for j in range(n))


def rows(polys, ids, d):
    W = {v: i for i, v in enumerate(mono(len(ids), d))}
    rows = []
    for f in polys:
        w = defaultdict(dict)
        for h, c in f.to_dict().items():
            assert all((j in ids or j == 6 or e == 0) for j, e in enumerate(h))
            v = tuple(h[j] for j in ids)
            assert sum(v) == 4
            w[v][h[6]] = int(c)
        if w:
            U = {v: P([c.get(k, 0) for k in range(max(c) + 1)]) for v, c in w.items()}
            g = P()
            for v in U.values():
                g = g.gcd(v)
            assert sum(c != 0 for c in g.coeffs()) == 1
            U = {v: f // g for v, f in U.items()}
        else:
            U = {}
        for l in mono(len(ids), d - 4):
            a = [P()] * len(W)
            for v, p in U.items():
                a[W[tuple(x + y for x, y in zip(v, l))]] = p
            rows.append(a)
    return rows


def piv(H):
    K = H.rref()[0]
    return [next(i for i, g in enumerate(v) if g) for v in K.tolist() if any(v)]


def determinant(V):
    V = [v[:] for v in V]
    W = len(V)
    D = P([1])
    for i in range(W):
        k = next((k for k in range(i, W) if V[k][i]), None)
        if k is None:
            return P()
        V[i], V[k] = V[k], V[i]
        for j in range(i + 1, W):
            if not V[j][i] and V[i][i] == D:
                continue
            a = V[j][i]
            b = V[i][i]
            row = V[j]
            for l in range(i + 1, W):
                if row[l] or a and V[i][l]:
                    row[l], rem = divmod(b * row[l] - a * V[i][l], D)
                    assert not rem
        D = V[i][i]
    return D


def specialize(A, p0, q0):
    return nmod_mat([[int(f(q0)) % p0 for f in row] for row in A], p0)


def common(A, rk, steps, p0=1531, q0=353):
    rng = Random(13487)
    r = len(A)
    c = len(A[0])
    G = P()
    print("matrix", r, c, "rank target", rk, flush=True)
    for l in range(steps):
        u = list(range(r))
        v = list(range(c))
        rng.shuffle(u)
        rng.shuffle(v)
        V = [[A[i][j] for j in v] for i in u]
        T = specialize(V, p0, q0)
        I = piv(T.transpose())
        J = piv(T)
        assert len(I) == len(J) == rk
        D = determinant([[V[i][j] for j in J] for i in I])
        assert D
        print("minor", l, "degree", D.degree(), flush=True)
        G = D.gcd(G)
    c, factors = G.factor()
    check = P([int(c)])
    for f, m in factors:
        check *= f**m
    assert check == G
    print(
        "common factors",
        sorted(
            [
                (str(f) if f.degree() < 12 else str(f.degree()) + " degree", k)
                for f, k in factors
            ]
        ),
        flush=True,
    )
    return factors
