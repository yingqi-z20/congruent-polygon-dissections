"""Integer checks for 分圆字符.md. Run with ordinary Python, no dependencies."""

from collections import Counter
from fractions import Fraction
from math import gcd, isqrt, prod


def require(condition, *context):
    if not condition:
        raise ValueError(*context)


def check_bounds():
    primes = [i for i in range(2, 485) if all(i % j for j in range(2, isqrt(i) + 1))]
    v = prod(Fraction(i, i - 1) for i in primes)
    require(v < Fraction(111, 10))
    require(
        (Fraction(111, 10) * 2 * Fraction(22, 21)) ** 2 < 483 * Fraction(108, 100) ** 2
    )
    require(2**22 > 128 * 11**4)
    require(Fraction(12, 11) ** 4 < 4)
    print("primes", len(primes), "U(484) <=", (10**12 * v).__ceil__(), "/ 10^12")


def root_symmetric(a, b, e, eps):
    """Possible shifts s with C=T^s conjugate(C), as a group-ring equality.

    Coefficients at the first point determine the only possible s-values.
    For these sparse polynomials (at most 6 terms) equality after evaluation
    at a primitive root of prime-power order of characteristic zero is exact.
    """
    terms = Counter([a, b])
    terms[0] += eps
    c = {x: y for x, y in terms.items() if y}
    x = min(c)
    return [
        s
        for s in ((x + y) % e for y in c)
        if all(c.get((s - z) % e, 0) == c[z] for z in c)
    ]


def check_cases(p, e):
    require(e >= p >= 11 and (e == p or e == p * p))
    counts = Counter()
    for a in range(e):
        for b in range(a, e):
            if a % p == b % p == 0:
                continue
            for eps in (-1, 1):
                shifts = root_symmetric(a, b, e, eps)
                if eps == 1:
                    ap = [t for t in {0, a, b} if (3 * t - a - b) % e == 0]
                    require(set(shifts) == {2 * t % e for t in ap}, e, a, b, eps)
                    for t in ap:
                        require(all(z == t or gcd(z - t, e) == 1 for z in (0, a, b)))
                else:
                    require(bool(shifts) == (not a or (a + b) % e == 0), e, a, b, eps)
                counts[eps, bool(shifts)] += 1
    print(
        "e",
        e,
        "mixed/direct non-symmetric,symmetric",
        *[counts[k, h] for k in (-1, 1) for h in (False, True)],
    )


if __name__ == "__main__":
    check_bounds()
    for prime, e in ((11, 11), (13, 13), (11, 121)):
        check_cases(prime, e)
