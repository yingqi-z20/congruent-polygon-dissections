#!/usr/bin/env python3
"""Exact checks for the four-copy papers. Requires only Python 3.10+.

Computes B_n by integer comparisons. The calculations for the Schur
complement take place in a Laurent ring over Z. No angle is sampled.
"""
from __future__ import annotations
import argparse
from math import gcd, lcm, prod
from collections import Counter


def bound(n: int) -> tuple[int, int, int]:
    """Smallest positive j, followed by r and the sufficient cutoff B_n."""
    if n < 5 or n % 2 == 0:
        raise ValueError("n must be odd and >= 5")
    m = (n - 1) // 2

    def succeeds(j):
        return n * (24*n*j+1)**n * (3*m+2)**j < 2 * (3*m+3)**j

    # The log of the left/right ratio is concave, positive at j=0
    # and tends to -infinity. Its nonnegative set is an interval.
    low, high = 0, 1
    while not succeeds(high):
        low, high = high, high * 2
    while high - low > 1:
        mid = (high + low) // 2
        if succeeds(mid):
            high = mid
        else:
            low = mid
    radius = 12*n*high + 1
    return high, radius, 2*(60+4*n+radius+2)


def figures(n: int) -> tuple[int, int]:
    """Euler phi and C(n), enumerating all orders a,b with lcm(a,b)|n."""
    divisors = [j for j in range(2, n+1) if n % j == 0]
    cap = max((lcm(a, b)//a + lcm(a, b)//b
               for a in divisors for b in divisors), default=0)
    return sum(gcd(j, n) == 1 for j in range(1, n+1)), cap


# Unrelated indeterminates. In particular u' and w' mean sigma(u) and
# sigma(w), which need not be ordinary complex conjugates.
VARS = "A C x s S t T u w U W".split()
ZERO = (0,)*len(VARS)


class Poly(dict):
    """Finite Laurent polynomial, keys are signed exponent tuples."""

    def __init__(self, other=0):
        if isinstance(other, int):
            other = {ZERO: other}
        super().__init__((e, c) for e, c in other.items() if c)

    def __add__(self, other):
        out = Counter(self)
        out.update(Poly(other))
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({e: -v for e, v in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        out = Counter()
        right = Poly(other)
        for a, x in self.items():
            for b, y in right.items():
                out[tuple(v+w for v, w in zip(a, b))] += x*y
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, p):
        if p < 0:
            if len(self) != 1 or abs(next(iter(self.values()))) != 1:
                raise ValueError("only invert units")
            e, c = next(iter(self.items()))
            return Poly({tuple(p*t for t in e): c**(-p)})
        result = Poly(1)
        for _ in range(p):
            result = result*self
        return result

    def __truediv__(self, other):
        return self * Poly(other)**-1


def var(j):
    return Poly({tuple(int(x == j) for x in VARS): 1})


A, C, X, s, S, t, T, u, w, U, W = map(var, VARS)
r, b = A*C, C/A
one = Poly(1)


def M(x, y):
    return [[1+x, 1+y**-1], [1+y, 1+x**-1]]


def N(y, vec):
    h, k, H, K = vec
    return [[0, h+k/y], [H+K*y, 0]]


def adj(m):
    (a, b0), (c, d) = m
    return [[d, -b0], [-c, a]], a*d-b0*c


def sandwich(left, *args):
    """left row times the listed matrices times the last column."""
    p = left
    for mat in args[:-1]:
        p = [p[0]*mat[0][j]+p[1]*mat[1][j] for j in range(2)]
    return p[0]*args[-1][0]+p[1]*args[-1][1]


def v(x):
    return [one, -x]


def entry(label, val):
    if val:
        raise ArithmeticError((label, list(val.items())[:3]))


def linear_tests():
    p = (s, t, S, T)
    q = (S, T, s, t)
    for sign in [1, -1]:
        x = sign*C**-1
        i = s+S+sign*(t/A+T*A)
        ii = s+r*S+sign*(T*A+C*t)
        entry("linear I", sandwich(v(one), N(x*b, q), v(one))+i)
        entry("linear II", sandwich(v(sign*A), N(x, p), v(x))+x*ii)


def fifteen():
    # v = -conj(s), and hence t = -A*S. Clear both determinants.
    p = (s, -A*S, S, -s/A)
    q = (p[2], p[3], p[0], p[1])
    z = [i*j for i, j in zip(p, q)]
    j1, d1 = adj(M(X*r, X*b))
    j2, d2 = adj(M(X/r, X/b))
    a0 = sandwich(v(one), N(X, z), v(X))
    a1 = sandwich(v(one), N(X*b, q), j1, N(X, p), v(X))
    a2 = sandwich(v(one), N(X/b, p), j2, N(X, q), v(X))
    lhs = (d1*d2*a0 - d2*a1 - d1*a2)*(A+1)*(C+X)*(C*X+1)
    rhs = -2*X*(C+1)*(X+1)*(s+S)*(s+r*S)*d1*d2
    if not rhs:
        raise ArithmeticError("trivial test")
    entry("equation 7", lhs-rhs)


def mixed(a, c, y, d, sign):
    z = a*c
    return (y+(1-z)*d, sign*a*(y+(1-z**-1)*d),
            -y+(1-z**-1)*d, sign*(-y+(1-z)*d)/a)


def cubic(sign):
    p = mixed(A, C, u, w, sign)
    q = mixed(A**-2, C**-2, U, W, sign)
    z = [i**2 for i in p]
    if sign == -1:
        x = C**2
        y, h = x/b**2, x/b
        a = sandwich(v(A**-2), N(x, q), v(x))
        entry("equation 10 first", a+2*U*(r-1)*(r+1)/A**2)
        g, det = adj(M(x/r, h))
        main = sandwich(v(one), N(y, z), v(one))
        via = sandwich(v(one), N(h, p), g, N(y, p), v(one))
        left = (det*main-2*via)*A**2*C**2*(A+1)*(C+1)
        right = 2*det*w**2*(A-1)*(C-1)*(r-1)**4
    else:
        x = C**-2
        y, h = x*b**2, x*b
        a = sandwich(v(one), N(y, q), v(one))
        entry("equation 11 first", a-2*W*(r-1)**2*(r+1)**2/(A**2*C**2))
        g, det = adj(M(x*r, h))
        main = sandwich(v(A**2), N(x, z), v(x))
        via = sandwich(v(A**2), N(h, p), g, N(x, p), v(x))
        left = (det*main-2*via)*C**2*(A+1)*(C+1)
        right = 2*det*u**2*(A-1)*(C-1)*(r-1)**2
    if not right:
        raise ArithmeticError("trivial test")
    entry(("second factor", sign), left-right)


def check():
    linear_tests()
    fifteen()
    for sign in [-1, 1]:
        cubic(sign)
    sample = bound(5)
    if sample != (473, 28381, 56926):
        raise ArithmeticError(sample)
    exceptions = {n: (p, c) for n in range(5, 701, 2)
                  for p, c in [figures(n)] if p <= c}
    if exceptions != {15: (8, 8)}:
        raise ArithmeticError(exceptions)
    primes = (3, 5, 7, 11, 13, 17, 19)
    if (prod(primes)*23 != 111546435
            or prod(i-1 for i in primes)*1000 <= 342*prod(primes)
            or 6**10 < 7**9 or 8**10 * 2**10 < 15**9):
        raise ArithmeticError(primes)
    return sample, exceptions


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, default=5)
    args = parser.parse_args()
    print("Symbolic identities and arithmetic checks passed", check())
    print("n =", args.n, "(phi, C) =", figures(args.n),
          "(j, r, B) =", bound(args.n))
