"""Opposite reflected nonagons (SP=-P), orders 9 and 18.
Check integer recurrences on the finite 3-primary quotient.
"""

from itertools import product
from line3 import add, sub, mul, unit, scale, conj


def test(m, b, X):
    c = max(b, 0)
    l = 3 + c - b
    n = m // 3
    s = 1 if m == 9 else -1
    # X=e^c t/theta, Y=e^c conjugate(t)/theta.
    Y = scale(-((-1) ** c), mul(unit(c, l), conj(X)))
    e = sub(unit(1, l), unit(0, l))
    theta = e if c else unit(0, l)
    zero = (0,) * l
    assert mul(sub(unit(0, l), unit(3, l)), X) == zero
    assert mul(sub(unit(0, l), unit(3, l)), Y) == zero
    L = list(product(range(3), repeat=l))
    basis = {x: i for i, x in enumerate(L)}
    h = len(L)

    def shift(i, x, z):
        return add(scale(s**i, mul(unit(i, l), x)), z)

    j1 = [
        (i + 1) % n * h + basis[sub(z, shift(i, X, zero))] for i in range(n) for z in L
    ]
    j2 = [
        (i - 1) % n * h + basis[sub(z, shift(i, Y, zero))] for i in range(n) for z in L
    ]

    def run(k):
        a = mul(theta, unit(k, l))
        d = mul(theta, unit(k + 1, l))
        R = [0] * (n * h)
        for i in range(n):
            for T, sign in ((X, s ** (i + 1)), (Y, -(s ** (i + 1)))):
                R[i * h + basis[shift(i, T, scale(sign, a))]] += 1
                R[i * h + basis[shift(i, T, scale(sign, d))]] -= 1
        B = [0] * len(R)
        # Every solution has sup norm at most 2. After 6 steps the
        # error is at most 2*(2/3)^6 < 1/2.
        for j in range(6):
            B = [v * 3**j - B[a] - B[d] for v, a, d in zip(R, j1, j2)]
        H = 3**6
        B = [(v + H // 2) // H for v in B]
        return all(v == 3 * t + B[a] + B[d] for v, t, a, d in zip(R, B, j1, j2))

    return [run(k) for k in range(9)]


if __name__ == "__main__":
    for m in (9, 18):
        for b in (-1, 0, 1):
            c = max(b, 0)
            ct = 0
            rem = []
            for a in product(range(3), repeat=3):
                if not a[0]:
                    continue
                x = (0,) * (c - b) + a
                ct += 1
                if all(test(m, b, x)):
                    rem.append(x)
            print(m, b, ct, len(rem), rem[:5])
            assert ct == 18 and not rem
