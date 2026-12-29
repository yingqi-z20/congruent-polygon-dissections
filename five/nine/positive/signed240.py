"""Compute and certify the least integral multiplier in the finite three-row system.
The direct check is in the integral group algebra, independently of the
character calculation. Standard library only.
"""

from fractions import Fraction
from itertools import product
from math import gcd, lcm


def check(p):
    if not p:
        raise ArithmeticError("finite group certificate")


class E:
    """Q[omega], represented as x + y*omega."""

    def __init__(self, x, y=0):
        if isinstance(x, E):
            self.x, self.y = x.x, x.y
        else:
            self.x, self.y = x, y

    def __add__(self, other):
        v = E(other)
        return E(self.x + v.x, self.y + v.y)

    __radd__ = __add__

    def __neg__(self):
        return E(-self.x, -self.y)

    def __sub__(self, v):
        return self + (-v)

    def __rsub__(self, v):
        return -self + v

    def __mul__(self, other):
        v = E(other)
        return E(
            self.x * v.x - self.y * v.y, self.x * v.y + self.y * v.x - self.y * v.y
        )

    __rmul__ = __mul__

    def inverse(self):
        n = self.x * self.x - self.x * self.y + self.y * self.y
        check(n != 0)
        return E(Fraction(self.x - self.y, n), Fraction(-self.y, n))

    def __truediv__(self, v):
        return self * E(v).inverse()


roots = [E(1), E(0, 1), E(-1, -1)]


def char(n):
    return roots[n % 3]


def det(a, b, c):
    return sum(
        a[k] * (b[(k + 1) % 3] * c[k - 1] - b[k - 1] * c[(k + 1) % 3]) for k in range(3)
    )


def calc(n):
    H = []
    d = []
    for x, y in zip(n[::2], n[1::2]):
        H.append(char(-x) + char(-y) + char(x + y))
        d.append(char(x + 2 * y))
    a, b, c = H
    u, v, z = d
    cols = [[a, v, 1], [1, b, z], [u, 1, c]]
    D = det(*cols)
    return [det(*(H if j == i else cols[j] for j in range(3))) / D for i in range(3)]


def tables():
    G = list(product(range(3), repeat=6))
    T = {u: calc(u) for u in G}
    D = lcm(*(a.denominator for v in T.values() for t in v for a in (t.x, t.y)))
    check(gcd(3, D) == 1)
    print("characters", len(G), "denominator", D)
    # multiply by D first, then inverse Fourier transform.
    data = [
        [[(int((z * c * D).x), int((z * c * D).y)) for z in v] for c in roots]
        for v in T.values()
    ]
    f = {}
    for i in G:
        x = [0] * 3
        y = [0] * 3
        for j, vals in zip(G, data):
            k = -sum(a * b for a, b in zip(i, j)) % 3
            for l, (p, q) in enumerate(vals[k]):
                x[l] += p
                y[l] += q
        check(y == [0] * 3 and all(t % len(G) == 0 for t in x))
        f[i] = tuple(t // len(G) for t in x)
    check(gcd(D, *(b for g in G for b in f[g])) == 1)
    # Direct convolution. Coefficients use the three coordinate pairs
    # (r^i, w*r^i), i=0,1,2. H_i uses the NEGATIVES of the three roots,
    # d_i translates by w-w^2=1+2w.
    for i in range(3):

        def shift(t, a, b):
            j = list(t)
            j[2 * i] = (j[2 * i] - a) % 3
            j[2 * i + 1] = (j[2 * i + 1] - b) % 3
            return tuple(j)

        v = [f[g][i] for g in G]
        print(
            "row",
            i,
            "nonzero",
            sum(t != 0 for t in v),
            "range",
            min(v),
            max(v),
            "sum",
            sum(v),
        )
        for g in G:
            a = sum(
                f[shift(g, u, v)][i] - D * int(not any(shift(g, u, v)))
                for u, v in [(-1, 0), (0, -1), (1, 1)]
            )
            a += f[g][(i + 1) % 3] + f[shift(g, 1, 2)][i - 1]
            check(a == 0)
    print("integral convolution verified", len(G) * 3)
    print("sufficient N", 12 * D)
    return D, f


if __name__ == "__main__":
    tables()
