"""七阶以内的解析递推，系数在 Z[z]/Φ_m 中，z 为所选本原根。"""

import math
import flint as f

ctx = f.fmpz_mpoly_ctx.get(["z", "h", "a", "b"])
z, h, a, b = ctx.gens()


def setup(q, R, X):
    global n, m, PP, D, A, E, V, Z
    e = q // 2
    m = 3 * q
    n = e if e % 3 == 1 else m - e
    PP = sum(v * z**j for j, v in enumerate(f.fmpz_poly.cyclotomic(m)))
    Z = [z**i % PP for i in range(m)]
    E = [(r * q + x * 3) % m for r, x in zip(R, X)]
    V = [j * n % m for j in E]
    sIdx = next((i for i in range(2, 7) if V[i] == 2 * q), None)
    if sIdx is None:
        return True
    plus = [i for i in range(2, 7) if i != sIdx and V[i] % q == 0]
    minus = [next(i for i in range(2, 7) if V[i] == (V[k] + m // 2) % m) for k in plus]
    if minus[0] == minus[1]:
        minus[1] = next(i for i in range(2, 7) if V[i] == V[minus[0]] and i != minus[0])
    idx = [0, 1, sIdx, plus[0], minus[0], plus[1], minus[1]]
    assert len(set(idx)) == 7
    E = [E[i] for i in idx]
    V = [V[i] for i in idx]
    D = [
        ctx.constant(0),
        ctx.constant(0),
        ctx.constant(1),
        a + h,
        a,
        b - (Z[(V[2] - V[5]) % m] + Z[(V[3] - V[5]) % m] * h),
        b,
    ]
    assert not sum(Z[v] * d for v, d in zip(V, D)) % PP
    A = [sum(Z[j * k % m] for j in E) % PP for k in range(m)]
    assert sum(not p for p in A) == 2
    return False


def primitive(P):
    if not P:
        return P
    g = math.gcd(*(int(c) for c in P.coeffs()))
    return P // g


def coeffs(F, j):
    C = [{} for _ in range(int(F.degrees()[j]) + 1)]
    for v, k in F.terms():
        e = int(v[j])
        v = list(v)
        v[j] = 0
        C[e][tuple(map(int, v))] = k
    return [ctx.from_dict(x) for x in C]


def eqs(T=7):
    """用带阶乘的系数递推，两奇异频率之间无须引入自由系数。"""
    R = {}
    for l in (n, m - n):
        W = [ctx.constant(1)]
        for t in range(1, min(T + 1, 2 * l % m)):
            Q = (
                sum(
                    math.comb(t, j)
                    * W[j]
                    * sum(Z[x * (l - j) % m] * d ** (t - j) for x, d in zip(E, D))
                    for j in range(t)
                )
                % PP
            )
            if (l - t) % 3 == 0:
                W.append(ctx.constant(0))
                if t == 1:
                    assert not Q
                else:
                    R[t] = primitive(Q)
            else:
                W = [w * A[(l - t) % m] % PP for w in W] + [-Q]
    return R


def elim(F, j, c, d):
    """将变量 j 代为 -c/d，清分母。"""
    Y = coeffs(F, j)
    return primitive(
        sum(p * (-c) ** i * d ** (len(Y) - 1 - i) for i, p in enumerate(Y)) % PP
    )


def norm(F):
    g = primitive(F.resultant(PP, 0))
    if not g:
        return f.fmpz_poly([0])
    assert g.degrees()[2:] == (0, 0)
    return f.fmpz_poly([g[(0, i, 0, 0)] for i in range(int(g.degrees()[1]) + 1)])
