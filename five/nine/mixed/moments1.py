"""Boundary moments and the exceptional small orders in the I6 calculation."""

import sympy as S
from itertools import combinations_with_replacement
from functools import cache
from flint import nmod_poly
from bands import kform, q, x, X, y, Y, z, Z, p, f2s, raw, rec

o, O, h, v = S.symbols("o O h v")
subsets = [
    {X: x, z: Y, Z: y},
    {X: -x, z: Y + x, Z: y - x},
    {y: (q * x - X) / 2, z: (x + X / q) / 2, Y: (X / q - x) / 2, Z: (X + q * x) / 2},
    {y: (x - X / q) / 2, z: (x + X / q) / 2, Y: (X - q * x) / 2, Z: (X + q * x) / 2},
]


def moments():
    M = S.Matrix([[v - 1, 1 / v], [v, 1 / v - 1]])
    a, b = M.inv() * S.Matrix([1, h])
    U = o - h * O - (x + v * (y - Z)) * a - ((z - Y) / v - X) * b
    V = O - h * o - (X + v * (Y - z)) * a - ((Z - y) / v - x) * b
    for i, sub in enumerate(subsets):
        A = o + O + (2 * x if i == 0 else 0 if i == 1 else x + X)
        B = o - O + (0 if i == 0 else 2 * x if i == 1 else x - X)
        d = 0 if i < 2 else x + X if i == 2 else q * x + X / q
        e = 0 if not i else 2 * x if i == 1 else x - X
        R = A - (A + 2 * d) * v + (A + d) * v**2
        T = B - B * v + (B - 3 * e) * v**2
        for g, t, k in [(U + V, R, -1), (U - V, T, 1)]:
            assert not S.cancel(
                ((v * v - v + 1) * g).subs(sub, simultaneous=True)
                - t
                - k * h * v**2 * t.subs(v, 1 / v)
            )
        print("moments", i, "verified")


def low():
    _, ent = kform(1)
    numerator, den = rec(raw(ent(1, -1)))
    assert S.expand(f2s(den) - 2 * q * q * (p * p - p + 1)) == 0
    G = f2s(numerator)
    for i, sub in enumerate(subsets):
        t = S.cancel(G.subs(sub, simultaneous=True))
        if i == 0:
            assert S.expand(t - 3 * x**2 * (p**2 + q**2) * (p**2 - p + 1)) == 0
            continue
        if i == 1:
            f = S.cancel(t / (3 * x))
            assert (
                S.cancel(
                    f - p**4 * f.subs(p, 1 / p) - x * (1 - q * q) * (p - 1) * (p**3 + 1)
                )
                == 0
            )
            rem = S.rem(f, p * p - p + 1, p)
            K = 2 * q * (Y - y + x)
            assert S.expand(rem - (p - 1) * (K - 2 * (1 + q * q) * x)) == 0
            for k in [1, -1]:
                assert S.expand(f.subs(p, k) - (K - k * (1 + q * q) * x)) == 0
            continue
        W = S.Poly(S.cancel(t.subs(x, 1) * q), X)
        assert W.degree() == 2
        for m, order in [(54, 27), (54, 54), (72, 72)]:
            prime = next(t * m + 1 for t in range(2, 500) if S.isprime(t * m + 1))
            root = pow(int(S.primitive_root(prime)), (prime - 1) // order, prime)
            assert len({pow(root, k, prime) for k in range(order)}) == order

            @cache
            def r(j, n=0):
                B = {p: pow(root, j, prime), q: root}
                return nmod_poly(
                    [int(a.diff(p, n).subs(B)) for a in reversed(W.all_coeffs())], prime
                )

            J = range(3, m, 6)
            assert all(r(j).degree() == 2 for j in J)
            count = 0
            for j, k, l in combinations_with_replacement(J, 3):
                a = r(j).gcd(r(k, int(k == j))).gcd(r(l, int(l == k) + int(l == j)))
                assert a.degree() == 0
                count += 1
            print(
                "case",
                i,
                "m",
                m,
                "order",
                order,
                "prime",
                prime,
                "root",
                root,
                "triples",
                count,
            )
    print("low orders checked")


if __name__ == "__main__":
    moments()
    low()
