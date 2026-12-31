"""Rational checks for the collision and exceptional-angle lemmas."""

from fractions import Fraction as Q


def lower(n, p):
    """Twice cosine, using pi < 22/7."""
    x = Q(22 * n, 7 * p)
    return 2 - x**2 + x**4 / 12 - x**6 / 360


def margin(p, a, n):
    t = abs((a * n + p) % (2 * p) - p)
    if t > p // 2:
        return -1
    b = lower(n, p)
    assert b > 1
    return (b - 1) ** 3 * (b + 3) / b - 4 * (2 - lower(t, p))


def check_grid():
    bounds = [
        max(margin(p, a, n) for n in range(1, 10))
        for p in range(31, 59, 2)
        for a in range(1, p + 1, 2)
    ]
    print("odd denominators and odd numerators", len(bounds))
    print("floor of 100000 times minimum lower bound", min(bounds) * 100000 // 1)
    assert min(bounds) > Q(1, 200)
    x = []
    for n in range(1, 10):
        b = 2 - Q(22 * n, 413) ** 2
        c = 1 - Q(22 * (26 - n), 700) ** 2 / 2
        assert b > Q(7, 4) and c > 0
        x.append((b**4 - 6 * b**2 - 3 + 8 * b * c) * 1000 // 1)
    assert min(x) > 0
    print("large denominators", x)


def algebra():
    import sympy as sp

    t, q, s, c, b = sp.symbols("T q s C B")
    r = s**2
    p = t * (t - q) ** 2 - r
    h = 4 * (t - 1) ** 2 * (3 * t - q) ** 2 - (t - q) ** 2
    g = sp.Poly(sp.rem(h, p, t), t)
    a0, b0 = g.nth(0), g.nth(1)
    assert sp.expand(a0 - 3 * (q**2 - 24 * r + 16 * q * r)) == 0
    assert sp.expand(b0 + 2 * (11 * q - 32 * q**2 + 24 * q**3 - 18 * r)) == 0
    assert sp.expand(g.nth(2) - (8 * q - 7) * (8 * q - 5)) == 0
    z = sp.resultant(t**3 - q * t - s, r + c * t**2 + b * t, t)
    assert sp.expand(z - z.subs(b, -b) - 2 * b * s * (b**2 - q * c**2 - 3 * c * r)) == 0
    d = 4 * ((1 - q) ** 2 - r) ** 2 - r**2 - r * (a0 + b0)
    for j, t0 in ((5, sp.Rational(1, 16)), (7, -sp.Rational(1, 48))):
        q0 = sp.Rational(j, 8)
        quotient = sp.cancel(d.subs(q, q0) / ((r - (1 - q0) ** 2) * (r - t0)))
        assert quotient == {5: 9, 7: -3}[j]
        a1, b1 = (v.subs({q: q0, r: t0}) for v in (a0, b0))
        c1 = -a1 - q0 * b1
        last = c1**2 - t0 * b1
        print(q0, t0, a1, b1, c1, last, sp.factorint(abs(last.p)))
        assert last == {5: sp.Rational(273, 65536), 7: -sp.Rational(7885, 196608)}[j]


if __name__ == "__main__":
    check_grid()
    algebra()
