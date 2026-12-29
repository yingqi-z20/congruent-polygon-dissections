"""Symbolic checks for the full rank bound after merging family C columns."""

from functools import cache
import sympy as S
from bands import kform, q, p, x, X, y, Y, z, Z

H, T, e = S.symbols("H T e")
term, _ = kform(3)
sub = {x: T - H / 2, X: T + H / (2 * q), z: T + H / 2, Z: T - H / (2 * q), y: 0, Y: 0}
left = S.Matrix([[1, -1]])


def M(l, a=0, b=0, base=0, s=1):
    return term(l + base, a, b).subs(sub).subs(p, s / q**base)


def red(f):
    return S.rem(S.expand(f), e**2 - e + 1, e)


def numerator(f):
    g, d = S.together(f.subs(H, 1)).as_numer_denom()
    assert red(d) != 0
    return red(g)


def extra():
    # relative frequency 0 is a secondary singular mode (j=3 mod 6).
    @cache
    def m(*l):
        return M(*l, base=3, s=e)

    def L(i):
        return S.Matrix([[e, 1]]) if not i else left

    def R(i):
        return S.Matrix([1, 1]) if not i else S.Matrix([1, -e * q**i])

    for i in [-2, 0, 2]:
        for mat in (L(i) * m(i), m(i) * R(i)):
            assert all(numerator(f) == 0 for f in mat)

    def second(i, j):
        a = (i - j + 2) // 2
        f = (L(i) * m(j, a, 2 - a) * R(j))[0]
        for d in [-1, 1]:
            if abs(i - j - d) == 1:
                u = int(d == 1)
                v = a - u
                f -= (
                    L(i) * m(j + d, v, 1 - v) * m(j + d).inv() * m(j, u, 1 - u) * R(j)
                )[0]
        return numerator(S.factor(f))

    # No coupling to the extra row from the main columns.
    assert second(0, -2) == second(0, 2) == 0
    g = second(0, 0)
    w = e * q**3
    for label, a in [
        ("coupling", second(2, 0)),
        ("adjacent pivot", numerator(q * w * w + (q - 1 + 2 * q * T) * w - 1)),
    ]:
        r = red(S.resultant(g, a, T))
        norm = red(r * r.subs(e, 1 - e))
        assert e not in norm.free_symbols and norm != 0
        factors = []
        for f, k in S.factor_list(norm, q)[1]:
            b = S.Poly(f, q)
            factors.append((b.degree(), int(b.LC()), k))
            assert f == q or f == q**4 - q**2 + 1 or abs(b.LC()) > 1
        print(
            label, "resultant norm (degree, leading coefficient, multiplicity)", factors
        )


def fourth():
    # Source and target are both frequency 1.
    @cache
    def inverse(j):
        if j in (-1, 1):
            return S.diag(1 / (1 + q**j), 0)
        return M(j).inv().applyfunc(S.factor)

    @cache
    def step(a, b):
        if a + b == 0:
            return S.Matrix([1, -q])
        j = 1 + a - b
        g = S.zeros(2, 1)
        for i in range(a + 1):
            for h in range(b + 1):
                if (i, h) != (a, b):
                    g += M(1 + i - h, a - i, b - h) * step(i, h)
        if a + b == 4:
            return S.factor((left * g)[0])
        if j in [-1, 1]:
            assert S.cancel((left * g)[0]) == 0
        return (inverse(j) * (-g)).applyfunc(S.factor)

    G = H**2 * (q**4 + 1) - 2 * H * T * q * (q - 1) * (q * q + 1) - 8 * T**2 * q**3
    expected = 3 * H * T * (q - 1) * G / (40 * q * (q + 1) * (q**4 + 1))
    assert S.cancel(step(2, 2) - expected) == 0
    print("fourth order entry at frequency 1 verified")


if __name__ == "__main__":
    extra()
    fourth()
