"""Test equal division by independent translations in Z[zeta_n].

A yes means piecewise translational equidecomposability of the k parts.
This tests a relaxation. It does NOT require copies to be congruent.
The mother polygon has vertices t*zeta_n**j. Specify t as a sequence of
integer coefficients (lowest degree first) and one common denominator.
"""
from __future__ import annotations

import argparse
from functools import cache
from math import gcd


def reduced(poly, divisor):
    """Remainder on division by a monic polynomial in ascending order."""
    v = list(poly)
    deg = len(divisor) - 1
    if not divisor or divisor[-1] != 1:
        raise ValueError("a monic divisor is required")
    for j in range(len(v)-1, deg-1, -1):
        if v[j]:
            k = v[j]
            for i, b in enumerate(divisor):
                v[j-deg+i] -= k*b
    return tuple(v[:deg])+(0,)*max(0, deg-len(v))


def exact_div(poly, divisor):
    v = list(poly)
    deg = len(divisor) - 1
    q = [0]*(len(v)-deg)
    for i in range(len(q)-1, -1, -1):
        k = q[i] = v[i+deg]
        if k:
            for j, b in enumerate(divisor):
                v[i+j] -= k*b
    if any(v):
        raise ArithmeticError("nonexact polynomial division")
    return tuple(q)


@cache
def cyclo(n: int) -> tuple[int, ...]:
    f = (-1,) + (0,)*(n-1) + (1,)
    for j in range(1, n):
        if n % j == 0:
            f = exact_div(f, cyclo(j))
    return f


def content(poly):
    return gcd(*poly)


def admissible(n: int, k: int, coeffs: tuple[int, ...], den: int = 1) -> bool:
    """Implement (1) and (2) of 逐片平移的等分判定.md exactly."""
    if any(type(i) is not int for i in (n, k, den, *coeffs)):
        raise TypeError("integer coefficients required")
    if n < 3 or k < 1 or den <= 0:
        raise ValueError("expect n>=3, k>=1 and a positive denominator")
    phi = cyclo(n)
    v = reduced(coeffs, phi)
    if not any(v):
        raise ValueError("the scale must be nonzero")
    if k == 1:
        return True
    # Multiply by zeta+1 (even n) or zeta-1 (odd n).
    sign = 1 if n % 2 == 0 else -1
    a = tuple(sign*b+c for b, c in zip(v+(0,), (0,)+v))
    if content(reduced(a, phi)) % (den*(k if n % 2 else 1)):
        return False
    if n % 2 and k % 2:
        return True
    # t*conj(t) is real. An integral real element of Z[zeta_n] is in O^+.
    norm = [0]*n
    nz = [(i, b) for i, b in enumerate(v) if b]
    for i, b in nz:
        for j, c in nz:
            norm[(i-j) % n] += b*c
    divisor = 2*den*den*k*(k if n % 2 else 1)
    return n*content(reduced(norm, phi)) % divisor == 0


def scaled(n: int, k: int, m: int = 1) -> bool:
    """Unit circumradius and translations in (1/m)Z[zeta_n]."""
    if any(type(i) is not int for i in (n, k, m)):
        raise TypeError("integers required")
    if n < 3 or k < 1 or m < 1:
        raise ValueError("expect n>=3, k>=1, m>=1")
    if n % 2 == 0:
        return (n//2)*m*m % k == 0
    return m % (k if k % 2 else 2*k) == 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("k", type=int)
    parser.add_argument("m", type=int, nargs="?", default=1)
    args = parser.parse_args()
    print("逐片平移等价等分" + ("可行" if scaled(args.n, args.k, args.m) else "不可行"))
    print("本项不判定整份全等。")


if __name__ == "__main__":
    main()
