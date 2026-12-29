"""Exact finite necessary conditions for the two mixed projections. Python 3.10+."""
from collections import Counter
from functools import cache
from itertools import product
from math import gcd, isqrt
import argparse


def primes_up_to(n):
    table = bytearray(n + 1)
    for p in range(2, n+1):
        if not table[p]:
            yield p
            if p*p <= n:
                table[p*p::p] = b'\x01' * ((n - p*p)//p + 1)


@cache
def factors(n):
    if n < 1:
        raise ValueError("positive argument required")
    result = []
    d = 2
    while d*d <= n:
        if n % d == 0:
            w = 1
            while n % d == 0:
                n //= d
                w *= d
            result.append((d, w))
        d += 1 if d == 2 else 2
    if n > 1:
        result.append((n, n))
    return tuple(result)


@cache
def order(l, p):
    if l % p == 0:
        raise ValueError("residue must be a unit")
    v = p-1
    for d, _ in factors(p-1):
        while v % d == 0 and pow(l, v//d, p) == 1:
            v //= d
    return v


def multiplier(c, p):
    """Return v=unremoved part, h=order of the common multiplier subgroup."""
    v = 1
    h = p-1
    for l, w in factors(abs(c)):
        f = order(l, p)
        if f % 2:
            h = gcd(h, f)
            v *= w
    return v, h


def cross_forms(p, m):
    """Quadratic correlations for the even/odd parts on m multiplicative cosets."""
    if m not in (2, 4, 6) or (p-1) % (2*m) == 0 or (p-1) % m:
        raise ValueError("need odd coset size and index 2,4,6")
    t = m//2
    base = next(x for x in range(2, p) if order(x, p) == p-1)
    tags = [-1]*p
    z = 1
    for i in range(p-1):
        tags[z] = i % m
        z = z*base % p
    if z != 1 or min(tags[1:]) < 0:
        raise ArithmeticError("coset coverage")
    # At shift base^k, divide all residues by base^k to reuse the shift-one pairs.
    pairs = Counter(zip(tags[1:-1], tags[2:]))
    if sum(pairs.values()) != p-2:
        raise ArithmeticError("pair count")
    def build(odd):
        forms = []
        for k in range(t):
            coeff = Counter()
            for (i0, j0), weight in pairs.items():
                i, j = (i0+k) % m, (j0+k) % m
                neg = (i >= t) != (j >= t)
                coeff[tuple(sorted((i % t, j % t)))] += -weight if odd and neg else weight
            forms.append(tuple((i, j, w) for (i, j), w in coeff.items() if w))
        return tuple(forms)
    return build(False), build(True)


def evaluate(forms, x):
    return tuple(sum(w*x[i]*x[j] for i, j, w in row) for row in forms)


def norm2(x):
    return sum(t*t for t in x)


def residue_table(odd, modulus):
    table = {}
    for z in product(range(modulus), repeat=len(odd)):
        key = tuple(v % modulus for v in (norm2(z), *evaluate(odd, z)))
        table.setdefault(key, []).append(z)
    return table


def exact_small_index(p, m, v, sign, g, u, choices, base):
    """Look for a normalized nonconstant sequence, checking every small-index solution."""
    even, odd = cross_forms(p, m)
    t = m//2
    B = max(isqrt(k*(v-2*((p-1)//m)*k)) for k in choices)
    # Tables only prune lifts. All surviving integer vectors in the box are checked.
    modulus = 23
    table = residue_table(odd, modulus)
    other = 29
    second = residue_table(odd, other)
    combined = modulus * other
    inv = pow(modulus, -1, other)
    h = (p-1)//m
    for k in choices:
        w0 = v-4*h*k
        target = k*(v-2*h*k)
        b = isqrt(target)
        if b > B:
            raise ArithmeticError("incorrect search box")
        for prefix in product(range(-b, b+1), repeat=t-1):
            x = (*prefix, k-sum(prefix))
            rest = target - norm2(x)
            if rest < 0:
                continue
            vals = tuple(-w0*xi-ci for xi, ci in zip(x, evaluate(even, x)))
            first_key = tuple(a % modulus for a in (rest, *vals))
            if first_key not in table:
                continue
            next_key = tuple(a % other for a in (rest, *vals))
            for r, s in product(table[first_key], second.get(next_key, ())):
                z = tuple(i + modulus * (((j-i)*inv) % other) for i,j in zip(r,s))
                boxes = [range(-b + (b+zi) % combined, b+1, combined) for zi in z]
                if any(not box for box in boxes):
                    continue
                # Determine the last square exactly before testing the correlations.
                for pre in product(*boxes[:-1]):
                    rem = rest - norm2(pre)
                    if rem < 0:
                        continue
                    ylast = isqrt(rem)
                    if ylast*ylast != rem:
                        continue
                    for a in {ylast, -ylast}:
                        if a % combined != z[-1]:
                            continue
                        y = (*pre, a)
                        if evaluate(odd, y) != vals:
                            continue
                        # The block through index 0 is one singleton plus (base-1)/2 pairs.
                        # When h>1 its singleton has exponent 0.
                        f0 = u+sign*g*w0
                        if h > 1 and base == 3 and f0 < 3:
                            continue
                        if h > 1 and base == 5 and f0 == 1:
                            if not any(u+2*sign*g*xi > 2*g*abs(yi)
                                       for xi, yi in zip(x, y)):
                                continue
                        if all(u+2*sign*g*(xi+e*yi) >= 0
                               for xi, yi in zip(x, y) for e in (1, -1)):
                            return True
    return False


def obstruction(c, p, P, exact=True):
    """None if all norm obstructions eliminated. Otherwise a reason to keep this c."""
    v, h = multiplier(c, p)
    if v == 1:
        return None
    g = abs(c)//v
    sign = 1 if c > 0 else -1
    if (P-c) % (2*p):
        raise ArithmeticError("wrong augmentation")
    u = (P-c)//p
    m = (p-1)//h
    if 2*h >= v:
        return None
    candidates = []
    for k in range(1, (v-1)//(2*h) + 1):
        w0 = v-4*h*k
        if u+sign*g*w0 < 1:
            continue
        # x_0 + ... + x_(m/2-1) = k, sum of squares of x and y = k(v-2hk).
        if k*k > (m//2)*k*(v-2*h*k):
            continue
        if m == 2:
            rem = k*(v-p*k)
            if rem < 0 or isqrt(rem)**2 != rem:
                continue
        if not exact or m > 6:
            return (m, "size")
        candidates.append(k)
    base = factors(P)[0][0]
    if candidates and exact_small_index(p, m, v, sign, g, u, candidates, base):
        return (m, "correlations")
    return None


def orientation(P, Q, r, s, exact=True):
    """P=r^i uses equal pairs of s-th roots. Q=s^j uses conjugate pairs of r-th roots."""
    # Candidate real values y=Q-rv with v even and y = +/-P (mod s).
    limit = (Q-1)//(r-1)
    for sign in (1, -1):
        start = ((Q-sign*P)*pow(2*r, -1, s)) % s
        for v in range(2*start, limit+1, 2*s):
            y = Q-r*v
            if abs(y) > P:
                continue
            if sign == 1 or obstruction(-y, s, P, exact):
                return False
    return True


def basic(P, Q, r, s):
    """Check the two necessary intervals without any floating point rounding."""
    U, V = (P-1)//(s-1), (Q-1)//(r-1)
    a, b = P//r, Q//s
    h = max(-((U-b)//r), -(a//s))
    h += 1-h % 2
    hp = max(-(-b//r), -(-a//s))
    return h <= min(b//r, (V-a)//s) and hp <= min((U+b)//r, (V+a)//s)


def square_candidates(limit):
    primes = set(primes_up_to(limit))
    for r in sorted(primes - {2}):
        # floor(phi*r). sqrt(5)*r is irrational, and floor may be taken before /2.
        a = (r + isqrt(5*r*r))//2
        for s in range(a-2, a+3):
            if s <= r or s not in primes:
                continue
            w = s*s-s*r-r*r
            if 1-r-s <= w <= s-r-1:
                yield r, s


def scan(limit):
    pairs = list(square_candidates(limit))
    print(f"odd prime pairs r<s<={limit} in the narrow interval: {len(pairs)}")
    candidates = [(r,s) for r,s in pairs if basic(r*r,s*s,r,s)]
    print("after basic tests:", len(candidates))
    for exact in (False, True):
        kept = []
        for r, s in candidates:
            if orientation(r*r, s*s, r, s, exact) or orientation(s*s, r*r, s, r, exact):
                continue
            kept.append((r,s))
        print("after" if exact else "before", "orbit correlation tests:", len(kept))
        candidates = kept
    print("unresolved by these arithmetic tests:", candidates)
    return candidates


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=100_000)
    options = parser.parse_args()
    scan(options.limit)
