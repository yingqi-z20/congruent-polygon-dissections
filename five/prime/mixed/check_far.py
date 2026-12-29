"""Rational boundary checks for 单角大平移续.md. Python standard library only."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations
from math import ceil, factorial, floor

from check_large import scanX


def check(flag, *args):
    if not flag:
        raise ArithmeticError(args)


def end_directions():
    for sign in (1, -1):
        for b, t, _, _ in scanX(Q(5, 14), Q(3, 8), sign, 4, 0):
            v = sign * t % 1
            if b < Q(3, 8):
                check(v + 2 * b == Q(3, 2), b, t)
            else:
                check(Q(3, 4) <= v <= Q(7, 8), b, t)


def forced_rows():
    # The indices are i*A+j*B in the V,SV formulas.
    # For the negative relative endpoint, forbid shifts in (0,1/2).
    # Each shift is affine. Endpoints of OPEN ranges may be integral
    # or half-integral, so test their full open segment, not its midpoint.
    def inside(a, b):
        k = floor(min(a, b))
        return k <= min(a, b) < max(a, b) <= k + Q(1, 2)

    reasons = 0
    for j, k, left, right in (
        (0, 1, Q(5, 14), Q(3, 8)),
        (1, 1, Q(5, 14), Q(3, 8)),
        *[(j, k, Q(5, 14), Q(3, 8)) for j in (-2, -5, -8) for k in (0, 1)],
        (-7, 0, Q(5, 14), Q(3, 8)),
        (-7, 1, Q(4, 11), Q(3, 8)),
        (-11, 0, Q(5, 14), Q(4, 11)),
        *[(-10, k, Q(5, 14), Q(4, 11)) for k in (0, 1)],
    ):
        check(inside(*[(j - 4 * k) * x + Q(3, 2) * k for x in (left, right)]), j, k)
        reasons += 1
    # At 3/8 and 3/4<T<7/8, use the positive endpoint.
    for j in (-3, -1, 2, 5):
        for k in (0, 1):
            a = [-j * Q(3, 8) - k * e for e in (Q(0), Q(1, 8))]
            if not k:
                check(0 < a[0] % 1 < Q(1, 2))
            else:
                check(inside(*a))
            reasons += 1
    for j in (-4, 4):
        check(inside(-j * Q(3, 8), -j * Q(3, 8) - Q(1, 8)))
        reasons += 1
    print("open angular segments and forbidden columns", reasons, "OK")


def atan(n):
    s = [Q((-1) ** i, (2 * i + 1) * n ** (2 * i + 1)) for i in range(33)]
    return sum(s[:-1]), sum(s)


def pi_bound():
    a, b = atan(5)
    c, d = atan(239)
    pi = Q(3141592653589793238462643383279502884197, 10**39)
    check(pi < 16 * a - 4 * d < 16 * b - 4 * c < pi + Q(1, 10**39))
    return pi


PI = pi_bound()
R = 1 << 88


@lru_cache(None)
def sine(n, i):
    # sin(2 pi i/n) = cos(pi * (1/2-2i/n)), |argument|<2.
    check(0 <= 2 * i <= n)
    z = PI * (Q(1, 2) - Q(2 * i, n))
    val = sum((-1) ** k * z ** (2 * k) / factorial(2 * k) for k in range(22))
    check(Q(2**44, factorial(44)) + Q(1, 10**39) < Q(1, R))
    return Q(round(R * val), R)


def exp_small(z):
    # |z|<1. Bound the tail by twice the first omitted term.
    check(abs(z) < 1)
    val = sum(z**k / factorial(k) for k in range(27))
    err = Q(2, factorial(27))
    return Q(floor(R * (val - err)), R), Q(ceil(R * (val + err)), R)


@lru_cache(None)
def expo(n, i, t):
    y = sine(n, i)
    lo, hi = sorted(t * (y + eps * Q(2, R)) / 16 for eps in (-1, 1))
    a, b = exp_small(lo)[0], exp_small(hi)[1]
    check(a > 0)
    return a**16, b**16


# (number of directions, inside step, outside step, t, integer dual)
dual = [
    (14, 5, 3, 1, [-50, -82, -38, 0, 30, 51, 60, 28]),
    (14, 5, 4, 2, [7, 44, 44, 24, 4, -28, -76, -47]),
    (16, 6, 3, 1, [-29, -82, -43, 20, 31, 27, -20, 61, 33]),
    (16, 6, 5, 1, [-8, 9, 8, 25, 15, 6, -5, -41, -11]),
    (22, 8, 5, 11, [26, 1, -163, -107, 161, 0, -66, 20, 16, 0, 3, 108]),
    (22, 8, 6, 2, [-4, 1, 72, 1, 12, 1, 4, 1, -10, 1, -81, 1]),
]


def real_rows():
    for n, b, v, t, row in dual:
        check(len(row) == 1 + n // 2)

        def col(i, n=n):
            return min(i % n, -i % n)

        lower = [Q(0)] * len(row)
        for i, w in enumerate(row):
            for j in (i, i - b, i + b):
                lower[col(j)] += w
            for sign in (1, -1):
                lower[col(i - sign * v)] += w * expo(n, i, t * sign)[w < 0]
        check(min(lower) > Q(1, 3) and sum(row) < 0, n, b, v, t)
        print(
            "angles",
            n,
            b,
            v,
            "t",
            t,
            "sum",
            sum(row),
            "minimum x1000 >=",
            floor(1000 * min(lower)),
        )


def laurent():
    # Determinants of the 5x5 even-direction system and the same
    # system with its first column changed to ones. Integer Laurent
    # polynomials in X=exp(t/sqrt(2)) and Y=exp(t).
    def det(replace):
        a = [[[] for _ in range(5)] for _ in range(5)]
        for i, (p, q) in enumerate([(0, 0), (1, 0), (0, 1), (1, 0), (0, 0)]):
            for j in (i, i - 3, i + 3):
                a[i][min(j % 8, -j % 8)].append((0, 0))
            for sign in (1, -1):
                j = i - 2 * sign
                a[i][min(j % 8, -j % 8)].append((sign * p, sign * q))
            if replace:
                a[i][0] = [(0, 0)]
        coeff = {}
        for perm in permutations(range(5)):
            sg = (-1) ** sum(x > y for i, x in enumerate(perm) for y in perm[i + 1 :])
            terms = [(0, 0)]
            for i, j in enumerate(perm):
                terms = [(x + p, y + q) for x, y in terms for p, q in a[i][j]]
            for t in terms:
                coeff[t] = coeff.get(t, 0) + sg
        return {t: c for t, c in coeff.items() if c}

    check(det(True) == {(-1, 0): 1, (1, 0): 1, (0, 0): -1})
    check(
        det(False)
        == {(s, t): 2 for s in (-1, 1) for t in (-1, 1)}
        | {(-1, 0): -1, (1, 0): -1, (0, 0): -1}
    )
    print("two Laurent determinants OK")


if __name__ == "__main__":
    end_directions()
    forced_rows()
    real_rows()
    laurent()
