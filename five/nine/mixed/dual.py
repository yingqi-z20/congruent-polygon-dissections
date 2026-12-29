"""Look for polynomial exclusion certificates by cutting planes.
No numerical test here establishes an exclusion. See dual_check.py.
"""

from functools import lru_cache
from math import factorial, comb
from cmath import exp, pi
import numpy as np
from scipy.optimize import linprog
from scipy.linalg import null_space


def power(d):
    return [(i, n - i) for n in range(d + 1) for i in range(n + 1)]


@lru_cache(None)
def moment(i, j):
    if (i - j) % 9:
        return 0.0
    r = exp(2j * pi / 9)
    return (
        2
        * sum(
            comb(i, l)
            * comb(j, k)
            * factorial(l + k)
            * factorial(i + j - l - k)
            * (r ** (l - k)).real
            for l in range(i + 1)
            for k in range(j + 1)
        )
        / factorial(i + j + 2)
    )


@lru_cache(None)
def basis(d):
    h = power(d)
    pos = {s: i for i, s in enumerate(h)}
    M = np.eye(len(h), dtype=complex)
    for i, j in h:
        if i > j:
            M[pos[i, j], pos[j, i]] = 1j
            M[pos[j, i]] = M[pos[i, j]].conj()
    a = power(d // 2)
    L = np.array([[M[pos[i + l, j + k]] for k, l in a] for i, j in a])
    return h, pos, M, L


def mats(maps, poly, d):
    h, pos, M, L = basis(d)
    A = []
    b = []
    tags = []

    def sub(i, j, x, q, s, F):
        return sum(
            comb(i, k)
            * comb(j, l)
            * x ** (i - k)
            * x.conjugate() ** (j - l)
            * q ** (k - l)
            * (F(l, k) if s else F(k, l))
            for k in range(i + 1)
            for l in range(j + 1)
        )

    for i, j in h:
        if i < j:
            continue
        v = sum(sub(i, j, *item, lambda p, q: M[pos[p, q]]) for item in maps)
        g = sub(i, j, *poly, moment)
        A.append(v.real)
        b.append(len(maps) * g.real)
        tags.append((i, j, 0))
        if i > j and (np.max(abs(v.imag)) > 1e-9 or abs(g.imag) > 1e-9):
            A.append(v.imag)
            b.append(len(maps) * g.imag)
            tags.append((i, j, 1))
    return np.array(A), np.array(b), tags, L


def fit(maps, poly, d, iterations=40):
    A, b, tags, L = mats(maps, poly, d)
    x = np.linalg.lstsq(A, b, rcond=1e-10)[0]
    V = null_space(A, rcond=1e-10)
    w = np.zeros(V.shape[1])
    rows = []
    vectors = []
    for _ in range(iterations):
        z = x + V @ w
        D = L @ z
        eig, y = np.linalg.eigh(D)
        if eig[0] > -1e-9:
            return
        for e in y.T[eig < min(-1e-9, 0.2 * eig[0])][:4]:
            rows.append(np.einsum("i,ijk,j->k", e.conj(), L, e).real)
            vectors.append(e.conj())
        B = np.array(rows)
        C = B @ V
        c = B @ x
        bounds = [(None, None)] * len(w)
        if len(w):
            a = linprog(
                np.zeros(len(w)),
                A_ub=-C,
                b_ub=c,
                bounds=bounds,
                method="highs",
                options={"primal_feasibility_tolerance": 1e-9},
            )
            if a.success:
                w = a.x
                continue
        h = linprog(
            c,
            A_eq=np.vstack([C.T, np.ones(len(c))]),
            b_eq=np.r_[np.zeros(len(w)), 1.0],
            method="highs",
        )
        if not h.success or h.fun >= -1e-9:
            return
        alpha = np.linalg.lstsq(A.T, h.x @ B, rcond=1e-10)[0]
        weights = [
            (i, j, s, float(a)) for (i, j, s), a in zip(tags, alpha) if abs(a) > 1e-13
        ]
        polys = [e * np.sqrt(p) for e, p in zip(vectors, h.x) if p > 0]
        return weights, polys, float(alpha @ b)


def rounded(maps, poly, d, scale=10**9):
    result = fit(maps, poly, d)
    if result:
        h, p, b = result
        return {
            "degree": d,
            "scale": scale,
            "f": [[i, j, s, round(t * scale)] for i, j, s, t in h],
            "squares": [
                [[round(z.real * scale), round(z.imag * scale)] for z in q] for q in p
            ],
        }


def centred(a, k, m, x):
    r = exp(2j * pi / 9)
    u = exp(2j * pi * k / m)
    return [(0, r**b, 0) for b in (0, a, -a)] + [
        (x, u, 0),
        (x.conjugate(), u.conjugate(), 1),
    ]


if __name__ == "__main__":
    import json

    cert = rounded(centred(4, 81, 360, 1j / 6), (0, 1, 0), 6)
    print(json.dumps(cert, indent=1))
