"""负号三元组的平移检验。"""

import field as F
from polys import a, b, h, ctx

M = F.M


def inter(F1, F2):
    """在不降次的整数点计算结式，再用牛顿插值还原。"""
    d1, d2 = [int(P.degrees()[2]) for P in (F1, F2)]
    h1, h2 = [max(int(e[1] + e[2]) for e, v in P.terms()) for P in (F1, F2)]
    deg = h1 * d2 + h2 * d1 - d1 * d2
    assert deg >= 0
    t = 0
    points = []
    Y = []
    while len(Y) <= deg:
        t += 1
        a, b = [F.coeffs(P.subs({1: t}), 2) for P in (F1, F2)]
        if len(a) != d1 + 1 or len(b) != d2 + 1:
            continue
        points.append(t)
        G = F1.subs({1: t}).resultant(F2.subs({1: t}), 2) % M.PP
        Y.append(F.coeffs(G, 1)[0] if G else F.f.fmpq_poly())
    for j in range(1, len(Y)):
        for k in reversed(range(j, len(Y))):
            Y[k] = (Y[k] - Y[k - 1]) / (points[k] - points[k - j])
    X = [Y.pop()]
    for i in reversed(range(len(Y))):
        X = (
            [Y[i] - points[i] * X[0]]
            + [X[j - 1] - points[i] * X[j] for j in range(1, len(X))]
            + [X[-1]]
        )
    F.trim(X)
    return X


def setup(q, R, X):
    assert M.V == [0, q, q // 2 * 3, q // 2 * 3, q // 2 * 5, q // 2 * 5, q // 2]
    M.D = [
        ctx.constant(0),
        ctx.constant(0),
        a,
        h - a,
        b,
        -M.Z[2 * q] * h - M.Z[q] - b,
        ctx.constant(1),
    ]
    M.A = [sum(M.Z[j * k % M.m] for j in M.E) % M.PP for k in range(M.m)]


def reduce_b(V, C):
    L = M.coeffs(C, 3)
    assert len(L) == 3
    B = L[-1]
    assert B and all(u == 0 for u in B.degrees()[1:])
    while V.degrees()[3] >= 2:
        Y = M.coeffs(V, 3)
        V = (B * V - Y[-1] * b ** (len(Y) - 3) * C) % M.PP
    return M.primitive(V)


def pre():
    P = M.eqs()
    R = {k: reduce_b(V, P[2]) for k, V in P.items() if k >= 4}
    S = [
        M.primitive(P[2].resultant(R[4], 3) % M.PP),
        M.primitive(R[4].resultant(R[5], 3) % M.PP),
        M.primitive(R[5].resultant(R[7], 3) % M.PP),
    ]
    if all(Y.degrees()[3] == 0 for Y in R.values()):
        S = [R[4], R[5], R[7]]
    else:
        assert all(
            R[j].degrees()[3] > 0 or R[k].degrees()[3] > 0 for j, k in ((4, 5), (5, 7))
        )
    assert all(F.degrees()[2] > 0 for F in S)
    return P, R, S


def eliminate(S):
    """只需剥去零根和单位根，余下的两结式经模素数检验互素。"""
    C = []
    for T in S[1:]:
        A = inter(S[0], T)
        B = []
        for x in F.guess():
            Q = F.strip(A, x)
            if len(A) > len(Q):
                B.append((x, len(A) - len(Q)))
                A = Q
        C.append((A, B))
    A0, B0 = C[0]
    A1, B1 = C[1]
    common = F.maybe_common(A0, A1)
    if common:
        raise ValueError("extra")
    return [x for x, w in B0 if any(y == x for y, u in B1)]


def solve(P, S, H):
    T = [F.mapv(V, 1, H) for V in S]
    A = []
    for t in T:
        A = F.gcd(A, F.coeffs(t, 2))
    if not A:
        raise ValueError("free A")
    for a0 in F.roots(A):
        B = []
        for V in P.values():
            Y = F.mapv(F.mapv(V, 1, H), 2, a0)
            B = F.gcd(B, F.coeffs(Y, 3))
        if not B:
            raise ValueError("free B")
        for b0 in F.roots(B):
            V = F.vals((H, a0, b0))
            if F.valid(V):
                yield V
