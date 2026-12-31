"""Bounds for the order of 5 and the compressed h=9 matrix. Python stdlib only."""

from fractions import Fraction
from math import isqrt, prod


def primes_small(n):
    return [a for a in range(2, n + 1) if all(a % d for d in range(2, isqrt(a) + 1))]


def residue_bound(f, primes):
    x = 5**f - 1
    lower = Fraction(4, 5)
    for prime in primes:
        if x % prime == 0:
            lower *= Fraction(prime - 1, prime)
            while x % prime == 0:
                x //= prime
    # The remaining prime divisors are >1000. We never use a probable-prime test.
    b = 0
    while 1000 ** (b + 1) <= x:
        b += 1
    return lower * Fraction(1000 - b, 1000)


def power_mod(n):
    # Z^6 = 2Z^5+2Z^4+2Z^3+2Z^2+2Z-1 (mod 5)
    v = [1] + [0] * 5
    for _ in range(n):
        v = [((a + v[-1] * b) % 5) for a, b in zip([0] + v[:-1], [-1] + [2] * 5)]
    return v


def main():
    pp = primes_small(10000)
    assert len(pp) >= 1200
    lower = prod(Fraction(i - 1, i) for i in pp)
    assert lower > Fraction(3, 50)
    print("small primes", len(pp), "phi/m >", Fraction(3, 50))
    for n, target in [(36, Fraction(19, 100)), (188, Fraction(3, 20))]:
        b, f = min((residue_bound(i, pp[:168]), i) for i in range(2, n, 2))
        assert pp[167] < 1000 < pp[168] and b >= target
        print("even f <", n, "minimum bound at", f, "floor times 10000", b * 10000 // 1)
    for n in (9, 21, 63):
        v = power_mod(n)
        print("Z power", n, v)
        if n == 63:
            assert v == [1, 0, 0, 0, 0, 0]
        else:
            # gcd test using Euclidean division over F5.
            v[0] = (v[0] - 1) % 5
            a = [1, 3, 3, 3, 3, 3, 1]
            while v and not v[-1]:
                v.pop()
            while v:
                while len(a) >= len(v):
                    s = a[-1] * pow(v[-1], -1, 5)
                    for j in range(1, len(v) + 1):
                        a[-j] = (a[-j] - s * v[-j]) % 5
                    while a and not a[-1]:
                        a.pop()
                a, v = v, a
            assert len(a) == 1


if __name__ == "__main__":
    main()
