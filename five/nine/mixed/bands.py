"""Fourier expansions for an order-six subgroup. SymPy and python-flint."""

from functools import cache
import sympy as S

x, X, y, Y, z, Z, q, p = S.symbols(
    "x X y Y z Z q p",
)
V = [x, X, y, Y, z, Z]
Mtr = S.Matrix


def kform(t):
    # q represent u; p = u^j central
    A = [(0, 1), (0, -1)]
    B = [(1, 0), (1, 3)]
    if t == 1:
        B = [(0, 0), (1, 0), (-1, 0)]
    if t == 3:
        B = [(1, 0), (-1, 0), (0, 0)]
    if t in [2, 4]:
        B = B + [(0, 0)]
    _, _, c, d, e = A + B
    if t == 1:
        rev = [0, 0, 0, 0, 1]
    elif t == 2:
        rev = [0, 0, 0, 0, 1]
    elif t == 3:
        rev = [0, 0, 0, 1, 1]
    elif t == 4:
        rev = [1, 1, 0, 0, 0]

    @cache
    def term(l=0, h=0, f=0):
        """Coefficient of s^(h+f) with displacement +h-f in Fourier frequency."""
        j = 3 + l if t == 1 else l
        P = p * q**l
        U = [0, 0, x, y, z]
        W = [0, 0, X, Y, Z]
        ag = [
            0,
            0,
            P ** c[0] * S.Integer(-1) ** (j * c[1]),
            P ** d[0] * S.Integer(-1) ** (j * d[1]),
            P ** e[0] * S.Integer(-1) ** (j * e[1]),
        ]
        res = S.zeros(2, 2)
        for k in range(2):
            if h + f == 0:
                res[k, k ^ rev[0]] = [2, 1, -1, -2, -1, 1][j % 6]
            for i in range(2, 5):
                r = S.sympify(ag[i]) ** (1 - 2 * k)
                u, v = (U[i], W[i]) if not k else (W[i], U[i])
                res[k, k ^ rev[i]] += r * u**h * v**f / S.factorial(h) / S.factorial(f)
        return res

    def right(l):
        if t == 1:
            return Mtr([1, -((p * q**l) ** 2)])
        if t == 3:
            return Mtr([1, -p * q**l])
        return Mtr([1, -1])

    left = Mtr([[1, -1]])
    for j in [-1, 1]:
        assert S.simplify(term(j) * right(j)) == S.zeros(2, 1)
        assert S.simplify(left * term(j)) == S.zeros(1, 2)

    @cache
    def part(l):
        return term(l).inv().applyfunc(S.factor)

    def T(l, h):
        return term(l, int(h == 1), int(h == -1))

    def ent(i, j):
        a = int(1 + (i - j) // 2)
        b = 2 - a
        out = (left * term(j, a, b) * right(j))[0]
        for k in [j - 1, j + 1]:
            if abs(k - i) == 1:
                out -= (left * T(k, i - k) * part(k) * T(j, k - j) * right(j))[0]
        return out

    return term, ent


from flint import fmpz_mpoly_ctx

names = "x X y Y z Z q p".split()
ctx = fmpz_mpoly_ctx.get(names)


def raw(f):
    assert not f.has(S.Float)
    n, d = S.together(f).as_numer_denom()

    def cvt(x):
        return ctx.from_dict(
            {i: int(a) for i, a in S.Poly(x, *(V + [q, p]), domain="ZZ").terms()}
        )

    return cvt(n), cvt(d)


def power(f, j=-1):
    return [h[j] for h in f.to_dict()]


def f2s(f):
    return sum(
        int(c) * S.prod(x**j for x, j in zip(V + [q, p], h))
        for h, c in f.to_dict().items()
    )


def poly(T):
    tr, ent = kform(T)
    P = []
    for i, j in [(1, 1), (-1, -1), (1, -1), (-1, 1)]:
        g = raw(ent(i, j))
        P.append(g)
    (a, b), (c, d), (e, f), (h, j) = P
    den = b * d * f * j
    val = a * c * f * j - e * h * b * d
    g = den.gcd(val)
    val = val // g
    den = den // g
    return val, den, P


def coeffs(g):
    L = power(g)
    return [
        ctx.from_dict(
            {h[:-1] + (0,): int(a) for h, a in g.to_dict().items() if h[-1] == i}
        )
        for i in range(max(L) + 1)
    ]


def bridge(t, h=4, j=1):
    term, ent = kform(t)
    r = Mtr([1, -((p * q**j) ** {1: 2, 2: 0, 3: 1, 4: 0}[t])])
    l = Mtr([[1, -1]])
    v = [r]
    for i in range(1, h + 1):
        a = sum((term(j + k, i - k, 0) * w for k, w in enumerate(v)), S.zeros(2, 1))
        if i < h:
            v.append(-term(j + i).inv().applyfunc(S.factor) * a)
        else:
            return (l * a)[0]


def rec(g):
    a, b = g
    v = a.gcd(b)
    return a // v, b // v


def groups(i):
    """Univariate coefficient arrays of numerators.  For II, IV we set
    (x, y, z) = (a+q*b, a-q*b, 2*c) and multiply each translation by q.
    """
    sym = ctx.gens()
    a, A, b, B, c, C, r, P = sym
    T = (
        [
            a * r + b * r * r,
            A * r + B,
            a * r - b * r * r,
            A * r - B,
            c * r * 2,
            C * r * 2,
        ]
        if i in [2, 4]
        else list(sym[:6])
    )
    num, den, (plus, minus, off, off2) = poly(i)
    for name, (f, g) in zip(
        ["+-", "-+", "++", "--", "det", "step4"],
        [off, off2, plus, minus, (num, den), rec(raw(bridge(i)))],
    ):
        f, g = rec((f, g))
        assert all(not any(v[:6]) for v in g.to_dict())
        u = f.compose(*(T + [r, P]))
        L = coeffs(u)
        print(
            "numerator", name, "degree", len(L) - 1, "den", S.factor(f2s(g)), flush=True
        )
        assert len(L) - 1 == max(power(f))
        yield L
