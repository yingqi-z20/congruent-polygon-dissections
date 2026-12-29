"""Ordinary area moments for the residual real-centre cases.  No numerical roots."""

from functools import cache
import sympy as sy
from bands import kform, x, X, y, Y, z, Z, p, q

a, b, c, v, r = sy.symbols("a b c v r")


def test(ty, number):
    term, _ = kform(ty)
    t, B = (b, -b) if number == 1 else (c, c)
    C = 0 if number == 1 else 2 * c
    sub = {p: 1, x: a + q * t, y: a - q * t, X: a + B / q, Y: a - B / q, z: C, Z: C}

    @cache
    def m(l, h, f):
        return term(l, h, f).subs(sub)

    @cache
    def moment(n, k):
        if n + k == 0:
            return sy.Matrix([1, 1]) / 5
        R = sy.Matrix([r, r]) if n == k else sy.zeros(2, 1)
        for l in range(n + 1):
            for j in range(k + 1):
                if (l, j) != (n, k):
                    R -= m(l - j, n - l, k - j) * moment(l, j)
        if n + k == 1:
            assert sy.cancel(R[0] - R[1]) == 0
            return sy.Matrix([R[0] / 2 + v * (n - k), R[0] / 2 - v * (n - k)])
        if (n - k) % 6 in (1, 5):
            return sy.factor(sy.cancel(R[0] - R[1]))
        return (m(n - k, 0, 0).inv() * R.applyfunc(sy.cancel)).applyfunc(sy.cancel)

    F3 = moment(2, 1)
    F5 = moment(5, 0)
    print(ty, number, "(2,1)", F3)
    d = q**2 - 1 if ty == 2 else q**2 + 1
    H = (q**2 + 1) / (q**2 - 1) if ty == 2 else (q**2 - 1) / (q**2 + 1)
    L = (q**4 + 1) / (q**4 - 1) if ty == 2 else (q**4 - 1) / (q**4 + 1)
    if number == 1:
        assert (
            sy.cancel(F3 - 2 * a**2 * (a * (q**4 - 1) + 4 * b * q**2) / (5 * d**2)) == 0
        )
        h5 = sy.factor(F5.subs(b, -a * (q**2 - q**-2) / 4))
        print(ty, number, "(5,0) after substitution", h5)
        fac = (q**4 - 1) ** -1 if ty == 2 else (q**4 - 1) / (q**4 + 1) ** 2
        assert (
            sy.cancel(
                h5
                + a**5
                * (q**8 + 40 * q**6 + 62 * q**4 + 40 * q**2 + 1)
                * fac
                / (240 * q**2)
            )
            == 0
        )
    else:
        assert sy.cancel(F3 - 2 * a * (a - c) * (a - 2 * c) * H / 5) == 0
        for k in (0, 2):
            h5 = sy.factor(F5.subs(a, k * c))
            print(ty, number, "(5,0) a/c=", k, h5)
            assert sy.cancel(h5 - (-2 if k == 0 else 18) * c**5 * L / 5) == 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    for ty in (2, 4):
        for n in (1, 3):
            test(ty, n)
