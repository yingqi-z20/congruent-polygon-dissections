"""分圆域的一元运算及正号三元组的消元。"""

import polys as M, flint as f
import math
from polys import z, h, a, b, ctx


def setK(q, R, X):
    global P, m, zz, d
    neg = M.setup(q, R, X)
    m = M.m
    P = f.fmpq_poly(f.fmpz_poly.cyclotomic(m))
    zz = f.fmpq_poly([0, 1])
    d = P.degree()
    return neg


def red(y):
    return y if y.degree() < d else y % P


def inv(y):
    g, p, q = y.xgcd(P)
    assert g == 1
    return p


def trim(c):
    while c and not c[-1]:
        c.pop()
    return c


def buf(n):
    return [f.fmpq_poly([]) for _ in range(n)]


def coeffs(F, j):
    v = buf(int(F.degrees()[j]) + 1)
    for e, c in F.terms():
        assert sum(e) == e[j] + e[0]
        v[int(e[j])][int(e[0])] = c
    return trim(v)


def lift(c, j):
    l = math.lcm(*(int(y.denom()) for y in c))
    return sum(
        ctx.from_dict(
            {
                tuple((k if i == 0 else (u if i == j else 0)) for i in range(4)): int(
                    value * l
                )
                for k, value in enumerate(y.coeffs())
            }
        )
        for u, y in enumerate(c)
    )


def rem(A, B):
    if len(A) < len(B):
        return A
    A = A[:]
    bi = inv(B[-1])
    while len(A) >= len(B):
        y = red(A[-1] * bi)
        for i in range(1, len(B) + 1):
            A[-i] = A[-i] - red(y * B[-i])
        trim(A)
    return A


def reduce_mod(A, p, x):
    def conv(w):
        return (
            sum(
                int(v.p) * pow(int(v.q), -1, p) * pow(x, i, p)
                for i, v in enumerate(w.coeffs())
            )
            % p
        )

    return f.nmod_poly([conv(v) for v in A], p)


def prime_root(m, minp=500):
    p = (minp // m + 1) * m + 1
    while not f.fmpz(p).is_prime():
        p += m
    for b in range(2, p):
        x = pow(b, (p - 1) // m, p)
        if all(pow(x, j, p) != 1 for j in range(1, m)):
            return p, x


def maybe_common(A, B):
    """若有不降次且互素的有限域像，则在原分圆域上互素。"""
    if not A or not B:
        return True
    lower = 1000
    for j in range(3):
        p, x = prime_root(m, lower)
        lower = p + 1
        try:
            F, G = reduce_mod(A, p, x), reduce_mod(B, p, x)
        except ValueError:
            continue
        if (
            F.degree() + 1 == len(A)
            and G.degree() + 1 == len(B)
            and F.gcd(G).degree() == 0
        ):
            return False
    return True


def gcd(A, B):
    while B:
        t = inv(B[-1])
        B = [red(t * v) for v in B]
        A, B = B, rem(A, B)
    return A


def evalp(A, x):
    val = f.fmpq_poly()
    for y in A[::-1]:
        val = red(val * x) + y
    return val


def strip(A, x):
    while A and not evalp(A, x):
        v = A[:]
        y = v.pop()
        for i in range(len(v) - 1, -1, -1):
            v[i], y = y, v[i] + red(x * y)
        assert not y
        A = v
    return A


def mapv(F, j, x):
    powers = [f.fmpq_poly([1])]
    for i in range(F.degrees()[j]):
        powers.append(red(powers[-1] * x))
    factors = {}
    l = 1
    for e, c in F.terms():
        E = list(map(int, e))
        k = E[0]
        E[0] = 0
        q = E[j]
        E[j] = 0
        v = red(powers[q].left_shift(k)) * int(c)
        key = tuple(E)
        factors[key] = factors.get(key, f.fmpq_poly()) + v
    l = math.lcm(*(int(y.denom()) for y in factors.values()))
    return ctx.from_dict(
        {
            (k, *E[1:]): int(value * l)
            for E, y in factors.items()
            for k, value in enumerate(y.coeffs())
            if value
        }
    )


def guess():
    return [f.fmpq_poly()] + [red(zz**i) for i in range(m)]


def roots(A, extra=()):
    """枚举 K 上全部线性因子，无法完成时显式报错。"""
    assert A
    ret = []
    for x in list(extra) + guess():
        if len(A) <= 1:
            break
        if not evalp(A, x):
            ret.append(x)
            A = strip(A, x)
    if len(A) <= 1:
        return ret
    if len(A) == 2:
        return ret + [red(-A[0] * inv(A[1]))]
    # 若 α 属于 K，α+shift·z 的有理最小多项式次数整除 [K:Q]，且它整除下式的范数。
    for shift in range(0, 10):
        H = lift(A, 1)
        T = H.compose(z, h - shift * z, a, b) % M.PP
        N = M.norm(T)
        assert N and N.degree() == d * (len(A) - 1)
        C = []
        for g, l in N.factor()[1]:
            if g.degree() > d or d % g.degree():
                continue
            Y = sum((h + shift * z) ** i * k for i, k in enumerate(g)) % M.PP
            J = gcd(A, coeffs(Y, 1))
            if len(J) == 2:
                x = red(-J[0] * inv(J[1]))
                if x not in ret:
                    ret.append(x)
            elif len(J) > 2:
                C.append(J)
        if not C:
            return ret
        if len(C) == 1:
            A = C[0]
    raise ValueError("nonseparating")


def cond_y(R):
    L = M.coeffs(R[2], 3)
    assert len(L) == 2
    c, d = L
    for s in (4, 7, 5):
        if not R.get(s):
            continue
        yield s, M.elim(R[s], 3, c, d)


def trip(R):
    F = R[2]
    if F.degrees()[3] < 1:
        raise ValueError("degenerate lead")
    Y = M.coeffs(F, 3)
    assert len(Y) == 2
    c, d = Y
    EQ = dict(cond_y(R))
    assert all(T.degrees()[2] > 0 for T in EQ.values())
    return EQ, c, d


def gen_h(R):
    EQ, c, d = trip(R)
    j = 5 if 5 in EQ else 7
    G = M.primitive(EQ[4].resultant(EQ[j], 2) % M.PP)
    if not G:
        raise ValueError("zero")
    F = coeffs(G, 1)
    extr = []
    DC = coeffs(d, 1)
    if len(DC) == 2:
        extr.append(red(-DC[0] * inv(DC[1])))
    if j == 5:
        aux = M.primitive(EQ[4].resultant(EQ[7], 2) % M.PP)
        if aux:
            remF = F[:]
            cand = []
            for x in extr + guess():
                if not evalp(remF, x):
                    cand.append(x)
                    remF = strip(remF, x)
            if len(remF) >= 2:
                auxF = coeffs(aux, 1)
                for x in extr + guess():
                    auxF = strip(auxF, x)
                remF = (
                    gcd(remF, auxF) if maybe_common(remF, auxF) else [f.fmpq_poly([1])]
                )
                cand += roots(remF)
            return cand
    return roots(F, extra=extr)


def lin(F, j):
    cs = coeffs(F, j)
    if len(cs) != 2:
        raise ValueError("linear")
    return red(-cs[0] * inv(cs[1]))


def base(R, hval):
    S = {k: mapv(v, 1, hval) for k, v in R.items()}
    C = S[2]
    assert C
    if C.degrees()[3] > 0:
        L = M.coeffs(C, 3)
        c, d = L
        F = []
        for t, V in S.items():
            if t == 2 or not V:
                continue
            Q = M.elim(V, 3, c, d)
            F = gcd(F, coeffs(Q, 2))
        if not F:
            if any(not M.elim(mapv(V, 1, hval), 3, c, d) for V in M.D[2:]):
                return
            raise ValueError(("free a", hval))
        for x in roots(F):
            yield x, lin(mapv(C, 2, x), 3)
    elif C.degrees()[2] > 0:
        x = lin(C, 2)
        F = []
        for t, V in S.items():
            if t == 2 or not V:
                continue
            Q = mapv(V, 2, x)
            F = gcd(F, coeffs(Q, 3))
        if not F:
            if any(not mapv(mapv(V, 1, hval), 2, x) for V in M.D[2:]):
                return
            raise ValueError(("free b", hval))
        for y in roots(F):
            yield x, y
    elif not C:
        raise ValueError(("degenerate C", hval))


def special(T=7):
    """两个相反对的正号项也都是 ω² 的情形。"""
    M.D = [
        ctx.constant(0),
        ctx.constant(0),
        ctx.constant(1),
        a * (h + 1),
        a * (h + 1) - h,
        h * (a - 1),
        1 + h * a,
    ]
    R = M.eqs(T)
    assert not R[2]
    V = {k: F // (a * (a - 1)) for k, F in R.items() if k != 2}
    for k, F in V.items():
        assert F * (a * (a - 1)) == R[k]
    assert V[4].degrees()[2] > 0 and V[7].degrees()[2] > 0
    G = V[4].resultant(V[7], 2) % M.PP
    assert G
    for H in roots(coeffs(G, 1)):
        if not H or H == -1:
            continue
        E = []
        for i, F in V.items():
            E = gcd(E, coeffs(mapv(F, 1, H), 2))
        if not E:
            raise ValueError(("free special", H))
        for A in roots(E):
            yield H, A, f.fmpq_poly()


def solve(T=7):
    if M.V[2] == M.V[3] == M.V[5]:
        yield from special(T)
        return
    R = M.eqs(T)
    for H in gen_h(R):
        for A, B in base(R, H):
            yield H, A, B


def vals(J):
    H, A, B = J
    result = []
    for F in M.D:
        y = f.fmpq_poly()
        for (k, i, j, l), v in F.terms():
            y += red(
                (zz ** int(k)) * (H ** int(i)) * (A ** int(j)) * (B ** int(l))
            ) * int(v)
        result.append(y)
    return result


def valid(V):
    if any(not x for x in V[2:]):
        return False
    for i, x in enumerate(V):
        if any(M.E[i] == M.E[j] and x == V[j] for j in range(i)):
            return False
    return True
