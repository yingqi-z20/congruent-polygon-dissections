"""Rational boxes for the common strict inequalities of the two eight-point tests."""

from fractions import Fraction as Q

F = 10**10


class I:
    def __init__(self, a, b=None):
        self.a = a
        self.b = a if b is None else b
        assert isinstance(a, int) and isinstance(self.b, int) and a <= self.b

    def __neg__(self):
        return I(-self.b, -self.a)

    def __add__(self, y):
        if isinstance(y, int):
            y = I(y * F)
        return I(self.a + y.a, self.b + y.b)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        if isinstance(y, int):
            y = I(y * F)
        t = (self.a * y.a, self.a * y.b, self.b * y.a, self.b * y.b)
        return I(min(t) // F, -(-max(t) // F))

    __rmul__ = __mul__

    def __truediv__(self, y):
        if isinstance(y, int):
            y = I(y * F)
        assert y.a > 0
        return self * I(F * F // y.b, -(-F * F // y.a))

    def split(self):
        m = (self.a + self.b) // 2
        return I(self.a, m), I(m, self.b)

    def __repr__(self):
        return f"[{self.a / F},{self.b / F}]"


def c(a, b=0):
    return (
        I(a * F) if isinstance(a, int) else a,
        I(b * F) if isinstance(b, int) else b,
    )


def mul(z, w):
    a, b = z
    d, e = w
    return a * d - b * e, a * e + b * d


def add(*vv):
    return (sum(z[0] for z in vv), sum(z[1] for z in vv))


def bar(z):
    return z[0], -z[1]


def neg(z):
    return -z[0], -z[1]


def norm(z):
    return z[0] * z[0] + z[1] * z[1]


def dot(v, z):
    return v[0] * z[0] + v[1] * z[1]


RT = I(17320508075, 17320508076)
assert RT.a**2 < 3 * F * F < RT.b**2
W = c(I(-F // 2), RT / 2)
WH = bar(W)


def probe(params, mode, price):
    a, y, x = params
    # x=tan(sigma/2), g=exp(-i sigma).
    co = (1 - x * x) / (1 + x * x)
    si = 2 * x / (1 + x * x)
    gap = 1 - a * (1 + co)
    if gap.b < 0:
        return True
    g = c(co, -si)
    u = neg(mul(WH, g))
    s = c(-1, y)
    m = (1 + RT * y) / 2
    n = (RT - y) / 2
    X = a + (m - n * x) / 2
    Y = (n + m * x) / 2
    assert X.a > 0
    if mode == "minus":
        v = c(1, x)
        scale = 1 + x * x / 2
        b = c(1)
        E = add(c(m, n), neg(mul(g, c(m, -n))))
    else:
        if mode == "plus" and x.a > 0 and not (Y.a <= 0 <= Y.b):
            return True
        t = Y / X
        z = I(min(0, t.a), min(0, t.b)) if mode == "left" else I(0)
        v = mul(bar(g), c(1, z))
        scale = 1 + z * z / 2
        b = mul(g, g)
        E = mul(add(bar(b), c(-1)), c(X, Y))
    # c+omega B, after division by omega b.
    ib = add(mul(bar(b), mul(add(WH, c(-1)), c(a))), E)
    # Use both scales separately. r <= 2 G / (y-a*sin(sigma))^2.
    if (dot(v, ib) + scale * price * a / 100).b >= 0:
        return False
    slope = y - a * si
    assert slope.a > 0
    if (dot(v, ib) + scale * gap * norm(ib) / (slope * slope)).b >= 0:
        return False
    # omega K(omega B); J(A); omega^2 K(A); and T(A) or U(A).
    f = mul(WH, u)
    b0 = add(mul(bar(f), c(a)), neg(mul(WH, bar(s))), c(-a))
    zb = add(mul(bar(b), b0), E)
    j = add(mul(u, c(a)), neg(s), c(-a))
    k = add(mul(bar(f), c(a)), neg(bar(s)), c(-a))
    last = add(mul(bar(u), add(c(a), s)), c(-a))
    if mode == "minus":
        last = bar(last)
    return all(dot(v, z).a > 0 for z in (zb, j, k, last))


def verify(params, mode, price, depth=0):
    if probe(params, mode, price):
        return 1, depth
    if depth > 36:
        raise ValueError(mode, params)
    j = max(range(3), key=lambda k: (3, 1, 6)[k] * (params[k].b - params[k].a))
    results = [
        verify(params[:j] + (sub,) + params[j + 1 :], mode, price, depth + 1)
        for sub in params[j].split()
    ]
    return sum(t[0] for t in results), max(t[1] for t in results)


def constants():
    # The trial angle 0.29 forces Y at a vertex, hence L < 1.34 a.
    t = Q(29, 100)
    co, si = 1 - t * t / 2, t - t**3 / 6
    assert -Q(498, 1000) * co + Q(245, 100) * t - Q(502, 2000) < 0
    assert Q(9, 8) * (Q(3, 2) * (co + t**4 / 24) - Q(866, 1000) * si) < Q(134, 100)
    assert (1 + Q(53, 1000) ** 2) / 2 < Q(502, 1000)
    theta = Q(22, 7) / 60
    assert theta / (1 - theta**2 / 2) < Q(53, 1000)


def main():
    if not __debug__:
        raise ValueError("Assertions required")
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sixth", action="store_true")
    args = parser.parse_args()
    constants()
    a = I((29 if args.sixth else 34) * F // 100, 502 * F // 1000)
    y = I(140 * F // 100, 245 * F // 100)
    x = I(0, 53 * F // 1000)
    for mode in ("left", "minus", "plus"):
        n, d = verify((a, y, -x if mode == "left" else x), mode, 134)
        print(mode, "boxes", n, "max depth", d)

    if args.sixth:
        t = Q(27, 100)
        co, si = 1 - t * t / 2, t - t**3 / 6
        assert -Q(498, 1000) * co + Q(265, 100) * t - Q(502, 2000) < 0
        assert Q(9, 8) * (Q(3, 2) * (co + t**4 / 24) - Q(866, 1000) * si) < Q(137, 100)
        a = I(46 * F // 100, 502 * F // 1000)
        y = I(240 * F // 100, 265 * F // 100)
        for mode in ("minus", "plus"):
            n, d = verify((a, y, x), mode, 137)
            print("high", mode, "boxes", n, "max depth", d)


if __name__ == "__main__":
    main()
