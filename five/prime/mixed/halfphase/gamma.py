import numpy as np
from scipy.optimize import linprog
from math import pi
from itertools import product
from functools import lru_cache


@lru_cache(8)
def mats(n, M, a, b, z, s, T, r, g=0, K=2**20):
    # a,b,z turns. halfwidth r. g in turns.
    Y = np.arange(M)[:, None] * (2 * pi / M)
    j = np.arange(1, n + 1)[None, :]
    A = 2 * pi * a
    B = 2 * pi * b
    Z = pi * z
    # H(theta)=U+V+W+X
    xerr = 3 * (np.exp(T * 2.23 / K) - 1)
    H = []
    e = 2 * pi / M
    d = 2 * pi * r
    for vals in ([Y + A - d, Y + A + d], [Y - B - d, Y - B + d], [-Y]):
        E = (e**2 + (4 * d * d if len(vals) > 1 else 0)) / 8 * (j**2)
        H.append([(np.c_[np.cos(u * j), np.sin(u * j)], np.c_[E, E]) for u in vals])
    m = T * np.cos(Y - Z)
    l, h = g
    gam = 2 * pi * (h - l) / 65536
    q = []
    for x in [-1, 1]:
        ph = Y - Z + x * 0.5 * d
        E = ((e**2 + d**2) * ((j + T) ** 2 + T)) * np.exp(
            T * (e + d)
        ) / 8 + j * j * gam * gam / 8
        P = 2 * np.exp(T * np.cos(ph))
        for shift in (l, h):
            q.append(
                (
                    np.c_[
                        np.cos(j * (ph + pi * 0.5 * s + s * shift * 2 * pi / 65536))
                        * P,
                        np.zeros((M, n)),
                    ],
                    np.c_[P * E, np.zeros((M, n))],
                )
            )
    H.append(q)
    S = np.exp(-np.maximum(m, 0))
    return H, S, np.r_[xerr * np.ones(n), np.zeros(n)]


def rows(R, w, all=False):
    H, S, E = R
    part = 0
    error = E
    for p in H:
        P, R = p[0]
        for q, r in p[1:]:
            z = (P @ w - R @ abs(w) > q @ w - r @ abs(w))[:, None]
            P, R = np.where(z, q, P), np.where(z, r, R)
        part = part + P
        error = error + R
    return part * S, error * S


def solve(box, s, T, n=10, M=512, loop=6, K=2**20, show=False):
    a, b, z, r, g = box
    args = a, b, z, s, T, r, g, K
    mat = mats(n, M, *args)
    v0 = mat
    w = np.zeros(n * 2)
    L = []
    for k in range(loop):
        G, E = rows(v0 if k == 0 else mat, w)
        if not k:
            J = np.arange(0, len(G), max(1, M // (6 * n + 5)))
            G, E = G[J], E[J]
        if k:
            val = G @ w - E @ abs(w)
            if show:
                print(k, best, min(val), np.sum(val <= 0))
            if min(val) > 1.0e-6:
                return w
            J = np.where(val < best * 0.7)[0]
            J = J[np.argsort(val[J])[:60]]
            G, E = G[J], E[J]
        L.append(np.c_[E - G, E + G, np.ones(len(G))])
        B = np.vstack(L)
        f = linprog(
            -np.eye(1, 4 * n + 1, 4 * n)[0],
            A_ub=np.vstack([B, np.ones(4 * n + 1)]),
            b_ub=np.r_[np.zeros(len(B)), 1],
        )
        if not f.success or -f.fun < 5.0e-6:
            return
        w = f.x[: 2 * n] - f.x[2 * n : 4 * n]
        best = -f.fun
