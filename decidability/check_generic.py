"""Cross-check the integer rule and the numerical slack used in the proof.

No generation of an actual dissection is attempted. In particular, the tests
are not a proof of the matching or integerization arguments.
"""
from dataclasses import replace
from math import gcd, isqrt
from generic import (ALL_RULE, MIN_A, MIX_RULE, OFFSET, POWER, RATE_RULE,
                     RING_MIN, RING_RULE, criterion, decide, demo, hidden_divisor,
                     natural, power_exception, primes, proved_composite,
                     split_factor, verify_witness)


def require(value, case):
    if not value:
        raise AssertionError(case)


def check_structure():
    """Test just the arithmetic reduction with A lowered to 2.

    The geometric implication is intentionally not used for small numbers.
    """
    small = primes(512)
    distinct = [set(p for p in small if x % p == 0)
                for x in range(513)]
    eligible = 0
    mixed = 0
    for n in range(3, 513):
        divisors = [d for d in range(2, n+1) if n % d == 0]
        for k in range(16, 513):
            mul = 1 if k % 2 else 2
            exception = any(4*a <= k <= 4*a*a and
                            (k-mul*a).bit_count() == 1
                            for a in divisors)
            require(exception == power_exception(n, k), ("exception", n, k))
            if (exception or n.bit_count() == 1 or k > 4*n*n or
                    4*gcd(n,k)**2 >= k or 4*max(distinct[n]) > k):
                continue
            eligible += 1
            ok = False
            for a in divisors:
                if 4*a <= k <= 4*a*a:
                    if len(distinct[a]) > 1 or (k % a and len(distinct[k-a]) > 1):
                        ok = True
                        break
                    if a % 2 and len(distinct[k-2*a]) > 1:
                        ok = True
                        mixed += 1
                        break
            require(ok, ("uncovered", n, k))
    require(eligible and mixed, "test must use the mixed branch")
    return eligible, mixed


def check():
    small = primes(500)
    reference = [n for n in range(2, 501)
                 if all(n % j for j in range(2, isqrt(n) + 1))]
    require(small == reference, "prime list")
    for m in range(1, 12001):
        # An independent characterization by a coprime divisor pair.
        factored = any(m % j == 0 and gcd(j, m//j) == 1
                       for j in range(2, isqrt(m)+1))
        require(bool(split_factor(m, small)) == factored, ("split", m))
    require(POWER == 2048 and OFFSET == 100, "constants")
    require(MIN_A == 102**2048 and MIN_A.bit_length() == 13666, "cutoff")
    require(decide(MIN_A-1, 3*(MIN_A-1)).answer == "未判定", "below")
    require(verify_witness(MIN_A, 3*MIN_A, decide(MIN_A, 3*MIN_A)), "at")
    # Just past the ceiling discontinuity b/a=2, H changes to 103.
    require(criterion(MIN_A, 3*MIN_A+1, 1, small) is None, "ceiling jump")
    require(verify_witness(2**16000, 3*2**16000, decide(2**16000, 3*2**16000)),
            "a is an even prime power")
    a = 3 * 2**16000
    require(verify_witness(a, a+2**16003, decide(a, a+2**16003)),
            "b is a prime power")
    require(criterion(a, 2*a-1, 1, small) is None, "short b")
    for offset in (1, 2, 31, a//2, a-1):
        require(verify_witness(a, 2*a+offset, decide(a, 2*a+offset)), offset)
    power_a = 1 << 15000
    b = 3*(1 << 14999)
    require(verify_witness(power_a, power_a+b, decide(power_a, power_a+b)),
            "only a is a prime power, not dividing b")
    require(criterion(3*power_a, 4*power_a, 3, small) is None,
            "proper prime-power divisor a dividing b")
    require(verify_witness(power_a, 4*power_a, decide(power_a, 4*power_a)),
            "a=n is a prime power dividing b")
    require(RING_MIN == 1 << 65536, "thin annulus threshold")
    n1 = (1 << 131072) + 1
    for b1 in (RING_MIN, n1-1, n1+1, 4*n1*n1):
        r1 = decide(n1, n1+b1)
        require(r1.rule == ALL_RULE and verify_witness(n1, n1+b1, r1),
                ("thin annulus", b1.bit_length()))
        for bad in (replace(r1, divisor=2), replace(r1, H=101),
                    replace(r1, answer="无解"), replace(r1, rule="other")):
            require(not verify_witness(n1, n1+b1, bad), "forged thin annulus")
        require(not verify_witness(n1, n1+RING_MIN-1, r1), "min b")
        require(not verify_witness(n1, n1+4*n1*n1+1, r1), "max b")
        require(not verify_witness(4*RING_MIN**2+1, 4*RING_MIN**2+1+RING_MIN, r1),
                "min square")
    maximum = 2*n1+4*n1*n1
    for k1 in (n1+4*n1*n1+1, maximum):
        witness = decide(n1, k1)
        require(witness.rule == MIX_RULE and verify_witness(n1, k1, witness),
                "mixed branch beyond the ordinary upper bound")
    require(decide(n1, maximum+1).answer == "未判定", "above")
    a1 = 3*RING_MIN
    for d1,b1 in ((5,RING_MIN+2), (3,4*a1*a1), (8,a1+1)):
        r1 = criterion(d1*a1, a1+b1, d1, small)
        require(r1 and r1.rule == RING_RULE and
                verify_witness(d1*a1, a1+b1, r1), ("proper divisor",d1))
    require(criterion(5*a1, a1+RING_MIN, 5, small) is None,
            "smaller is a prime power dividing larger")
    a1 = RING_MIN+1
    r1 = criterion(2*a1, a1+RING_MIN, 2, [])
    require(r1 and verify_witness(2*a1, a1+RING_MIN, r1), "twice odd")
    for x in range(1,12001):
        if proved_composite(x):
            require(any(x%p == 0 and x > p for p in small), ("one-sided",x))
    require(not proved_composite(2701) and 2701 == 37*73, "pseudoprime")
    n2 = 3**83000
    for k2 in (2*n2-1, 2*n2-2):
        w = hidden_divisor(n2, k2)
        require(w and w.rule == RATE_RULE and w.tested_quotients == 1 and
                verify_witness(n2,k2,w), "hidden witness")
        for bad in (replace(w, tested_quotients=2), replace(w, divisor=3),
                    replace(w, answer="未判定")):
            require(not verify_witness(n2,k2,bad), "forged hidden witness")
    require(hidden_divisor(n2, n2) is None, "large gcd")
    require(hidden_divisor(n2, 1 << 131073) is None, "below cutoff")
    b2 = 5**57000
    a2 = 3**83000
    mix = criterion(5*a2, a2+b2, 5, small)
    require(mix and mix.rule == MIX_RULE and
            verify_witness(5*a2, a2+b2, mix), "mixed branch")
    require(not verify_witness(5*a2, a2+b2, replace(mix,factor_c=3)),
            "forged mixed witness")
    eligible, mixed = check_structure()
    n, k = demo()
    a, b = n//11, k-n//11
    require(gcd(n, k) == 1 and a % 6 == b % 35 == 0, "demo arithmetic")
    earliest = decide(n, k)
    require((earliest.divisor, earliest.H) == (8, 102) and
            verify_witness(n, k, earliest), "first valid demo split")
    result = decide(n, k, 11)
    require((result.divisor, result.H) == (11, 103), "demo witness")
    require(verify_witness(n, k, result), "demo check")
    for bad in (replace(result, H=102), replace(result, divisor=9),
                replace(result, factor_a=1), replace(result, factor_b=2),
                replace(result, answer="未判定")):
        require(not verify_witness(n, k, bad), ("bad certificate", bad))
    require(natural("0x" + format(n, "x")) == n, "hex input")
    require(natural("1"+"0"*7000) == 10**7000, "long decimal")
    for n0 in range(3, 97):
        require((decide(n0, 3).answer == "有解") == (n0 == 4 or n0 % 3 == 0),
                ("three", n0))
        require(decide(n0, 4).answer == "有解", ("four", n0))
        require(decide(n0, 2*n0).answer == "有解", ("sectors", n0))
    require(decide(5, 6).answer == "未判定", "no false negative")
    # Worst exponent at a=H^2048 in the displayed terminal inequality.
    for h in (102, 103, 127, 128, 129, 1000):
        x = h**2048
        # Multiply the terminal inequality by a^13 and use m>=a.
        lhs = h**400 * (2*(h**200*x**12//h**1024 +
                            2*h**250*x**12//h**768 +
                            h**500) + x**8)
        require(2*h**6*lhs < x**12, ("final margin", h))
    return (f"12000 factor checks, arithmetic reduction {eligible} cases "
            f"({mixed} mixed), cutoffs and two large examples")


if __name__ == "__main__":
    print(check())
