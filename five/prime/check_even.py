"""Exact arithmetic checks for the even-order denominator argument."""

from math import gcd, isqrt, lcm
from fractions import Fraction


def require(ok):
    if not ok:
        raise ValueError("failed identity")


def fibluc(n):
    a, b = 0, 1
    for _ in range(abs(n)):
        a, b = b, a + b
    B = 2 * b - a
    if n < 0:
        return ((1 if n % 2 else -1) * a, (-1 if n % 2 else 1) * B)
    return a, B


def check_recurrence():
    # Check the closed form against the unique periodic solution.
    for n in range(1, 201):
        den = 5 * fibluc(n)[0]
        y = [Fraction((-1) ** i * fibluc(n - 2 * i)[1], den) for i in range(n)]
        for i, v in enumerate(y):
            require(3 * v + y[i - 1] + y[(i + 1) % n] == int(i == 0))
        require(lcm(*(z.denominator for z in y)) == den)
    print("periodic equations and minimal denominators verified for N=1..200")


def check_characters():
    # Parameterise a character of order h by q*j, (j,h)=1. A surviving
    # primitive factor a has residue -q*j mod h. The product then has
    # index h*k with (k,q)=1; it cancels over every proper subperiod.
    total = folded = 0
    for h in (6, 12, 18, 30, 66, 78, 102):
        for q in range(2, 48):
            for j in range(1, h):
                if gcd(h, j) != 1:
                    continue
                for k in range(q):
                    a = h * k - q * j
                    if gcd(a, h * q) != 1:
                        continue
                    require(gcd(k, q) == 1)
                    total += 1
                    for n in range(1, q):
                        if q % n == 0:
                            require(k * n % q != 0)
                            folded += 1
    print("retained products", total, "vanishing subsums", folded)


def check_size():
    bound = 5 * fibluc(6545)[0]
    k = isqrt(bound - 1) + 1
    require((k - 1) ** 2 < bound <= k**2 and k > 10**684)
    print("5*F_6545 digits", len(str(bound)), "minimum k digits", len(str(k)))
    print("ceil(sqrt(5*F_6545))", k)
    # The difference between the two sides of the rank bound for prime q
    # is 2*((p-3)*q - 7*p + 3), increasing in q. At q=2p it is positive
    # and increasing for p >= 11.
    require(2 * 11**2 - 13 * 11 + 3 > 0 and 4 * 11 - 13 > 0)


if __name__ == "__main__":
    check_recurrence()
    check_characters()
    check_size()
