"""Exact local checks for the accompanying proofs. Run with python3 -B verify.py."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import gcd, isqrt


def check_widths():
    # Compare the distinct-exponent triples in Theorem 2, section 3.
    # Normalize both minima to 0. The actual difference of minima is fixed
    # by equality of means. All widths below are tripled to avoid fractions.
    shapes = list(combinations_with_replacement(range(19), 2))
    def ac(shape):
        triple = (0, *shape)
        return Counter(x-y for x in triple for y in triple)
    autocorr = {s: ac(s) for s in shapes}
    count = 0
    for i, j in product(shapes, repeat=2):
        if autocorr[i] == autocorr[j]:
            continue
        first = [3*t-sum(i) for t in (0, *i)]
        second = [3*t-sum(j) for t in (0, *j)]
        different = set(autocorr[i]) | set(autocorr[j])
        delta = [d for d in different if autocorr[i][d] != autocorr[j][d]]
        assert 3*(max(delta)-min(delta)) > max(first+second)-min(first+second)
        count += 1
    for p, q, factor in [(2, 1, 6), (1, 2, 3)]:
        assert p*p+9-q*q == 2*factor and 3*p == factor and p+q == 3
    print("Laurent width comparisons", count)


def check_reassembly():
    # D5 acts on the basis r^i C^j f. Test the identities for all 5 choices
    # of cyclic label, using the involution C r C = r^-1.
    def act(poly, k=0, flip=0):
        return {((k+(-1 if flip else 1)*i) % 5, j ^ flip): n
                for (i, j), n in poly.items()}
    def combine(*terms):
        out = Counter()
        for c, v in terms:
            for i, n in v.items():
                out[i] += c*n
        return {i: n for i, n in out.items() if n}
    def add(a, b):
        return combine((1, a), (1, b))
    def sub(a, b):
        return combine((1, a), (-1, b))
    for i, eps in product(range(5), (-1, 1)):
        f = {(i, 0): 1}
        rf, cf = act(f, 1), act(f, flip=1)
        crf = act(rf, flip=1)
        pos, neg = ((add(f, cf), add(rf, crf)) if eps == -1
                    else (add(f, crf), add(rf, cf)))
        # Coefficient at +t/2 after subtracting the reflected total.
        lhs = sub(pos, act(neg if eps == -1 else pos, flip=1))
        h = combine((1, f), (eps, crf))
        rel = sub(h, act(h, 1))
        assert lhs == rel
        if eps == -1:
            assert sub(pos, neg) == rel and act(pos, flip=1) == pos
        else:
            assert pos == h and neg == act(h, 1)
            assert act(h, 3) == add(act(f, 3), act(act(f, 3), flip=1))
            assert sub(h, act(h, 3)) == combine(*[(1, act(rel, j)) for j in range(3)])
    print("D5 reassembly identities", 10)


def check_orbit():
    # In the proof of (19) the coefficients w solve
    # (k0 - k2) W = k2 - rho in Z[C5].
    count = 0
    for k0, k1, k2, rho in product(range(5), repeat=4):
        if k0 == k2:
            continue
        step = (k0-k2) % 5
        n = ((rho-k2)*pow(step, -1, 5)) % 5
        w = [-int(i in {(j*step) % 5 for j in range(n)}) for i in range(5)]
        for i in range(5):
            assert w[(i-k0) % 5]-w[(i-k2) % 5] == int(i == k2)-int(i == rho)
        h = [w[(i-k1+rho) % 5]-w[i] for i in range(5)]
        assert (not any(h)) == (rho in (k1, k2))
        count += 1
    print("C5 orbit coefficient cases", count)


def check_totients():
    n = phi = 1
    count = 0
    for p in range(5, 4484):
        if any(p % i == 0 for i in range(2, isqrt(p)+1)):
            continue
        n *= p
        phi *= p-1
        count += 1
        if 2 <= count <= 606:
            assert 5*phi > n+20
    assert count == 607 and 5*phi < n
    assert 5*20 > 25+20
    # Recompute the two finite thresholds from scratch, omitting prime 5.
    for start, multiplier, first_failure in ((2, 4, 5), (3, 6, 607)):
        total = 0
        size = units = 1
        for p in range(start, 4484):
            if p == 5 or any(p % i == 0 for i in range(2, isqrt(p)+1)):
                continue
            total += 1
            size *= p
            units *= p-1
            if multiplier*units <= size:
                break
        assert total == first_failure and multiplier*units < size
        assert p == (13 if start == 2 else 4483)
    print("Prime factors in the sufficient bound", count-1)
    print("Minimum distinct prime factors when 5 does not divide finite m", 5, 607)


def angular_rows(m, a, b):
    # Construct the full 2m by 2m matrix directly from the two actions h and hC.
    for i in range(m):
        yield [(i+x) % m for x in a] + [m+(i-y) % m for y in b]
        yield [(i+y) % m for y in b] + [m+(i-x) % m for x in a]


def nullity_mod3(m, a, b):
    # Entries 1 and 2 are stored in disjoint bitsets. No Fourier transform.
    basis = {}
    for indices in angular_rows(m, a, b):
        x = y = 0
        for col in indices:
            bit = 1 << col
            if x & bit:
                x ^= bit
                y |= bit
            elif y & bit:
                y ^= bit
            else:
                x |= bit
        while x | y:
            pivot = (x | y).bit_length()-1
            if (y >> pivot) & 1:
                x, y = y, x
            if pivot not in basis:
                basis[pivot] = (x, y)
                break
            v, u = basis[pivot]  # negative of a normalized basis row
            empty, other = ~(x | y), ~(u | v)
            x, y = (empty & u) | (x & other) | (y & v), (empty & v) | (y & other) | (x & u)
    return 2*m-len(basis)


def ordinary_nullity(m, a, b):
    matrix = []
    for indices in angular_rows(m, a, b):
        matrix.append([indices.count(i) % 3 for i in range(2*m)])
    rank = 0
    for j in range(2*m):
        for i in range(rank, 2*m):
            if matrix[i][j]:
                matrix[rank], matrix[i] = matrix[i], matrix[rank]
                break
        else:
            continue
        r = matrix[rank]
        for i in range(rank+1, 2*m):
            s = matrix[i]
            q = s[j]*r[j]
            matrix[i] = [(x-q*y) % 3 for x, y in zip(s, r)]
        rank += 1
    return 2*m-rank


def shapes(m, k):
    # Independent translations of the two multisets preserve d3, as they
    # amount to permuting the two input halves and the output rows.
    for tail in combinations_with_replacement(range(m), k-1):
        t = (0, *tail)
        if all(t <= tuple(sorted((y-x) % m for y in t)) for x in set(t)):
            yield t


def odd_cancellation(m, a, b):
    # A complex character odd on the half-turn and pairing all values
    # into opposites contradicts the vertical length identity.
    if m % 2 or len(a) != 4:
        return False
    for d in range(2, m+1, 2):
        if m % d or (m//d) % 2 == 0 or (b[0]-b[1]) % d != d//2:
            continue
        values = sorted(x % d for x in a)
        if values == sorted((x+d//2) % d for x in a):
            return True
    return False


def check_angular():
    print("m  tested  skipped_by_length  max_d3  upper")
    for m in (1, 2, 3, 4, 7, 8, 9, 11, 13, 14, 16, 17, 19, 21):
        seen = skipped = largest = 0
        limit = m+(2 if m % 3 == 0 else 1)
        for k in (3, 4, 5):
            for a, b in product(shapes(m, k), shapes(m, 6-k)):
                if gcd(m, *a, *b) != 1:
                    continue
                if odd_cancellation(m, a, b):
                    skipped += 1
                    continue
                d3 = nullity_mod3(m, a, b)
                if m <= 7 or seen % 233 == 0:
                    assert d3 == ordinary_nullity(m, a, b)
                assert d3 <= limit, (m, a, b, d3)
                seen += 1
                largest = max(largest, d3)
        assert seen
        print(m, seen, skipped, largest, limit)


def check_four_angles():
    # Derive the small list of orders needed in Theorem 8 without relying
    # on the case analysis of intersections of the three cosets.
    from math import lcm
    orders = set()
    for small in (3, 4):
        second = small
        while 2*second+4*small > small*second:
            q = lcm(small, second)
            if q >= 4 and q % 5:
                orders.add(q)
            second += 1
    assert orders == {4, 6, 9, 12, 21, 24, 28, 33}
    pairings = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))
    # For every difference d and relative sign, store the characters j for
    # which the two signed numbers are opposite. All tests are in Z/(2q).
    cases = 0
    for q in sorted(orders):
        opposite = {(d, flip): sum(1 << j for j in range(q)
                                   if (2*d*j + q*flip - q) % (2*q) == 0)
                    for d in range(q) for flip in (0, 1)}
        for tail in combinations(range(1, q), 3):
            a = (0, *tail)
            if gcd(q, *a) != 1:
                continue
            two_pairs = (q % 2 == 0 and
                         all((x+q//2) % q in a for x in a))
            for signs in product((0, 1), repeat=3):
                s = (0, *signs)
                zeros = 0
                for i, j, u, v in pairings:
                    zeros |= (opposite[(a[i]-a[j]) % q, s[i] ^ s[j]] &
                              opposite[(a[u]-a[v]) % q, s[u] ^ s[v]])
                if 2*zeros.bit_count() > q:
                    assert two_pairs, (q, a, s)
                cases += 1
    print("Signed four-angle cases", cases, "orders", sorted(orders))


def check_free_signs():
    # Theorem 9 uses signs copied between layers j and odd-j.
    # Verify the line sums and the conjugation symmetry on finite samples.
    for m in (2, 4, 6, 8, 12, 18, 28, 42, 54, 72, 84, 126, 154):
        remainder = m
        factors = {}
        for p in range(2, m+1):
            if remainder % p:
                continue
            power = 1
            while remainder % p == 0:
                remainder //= p
                power *= p
            factors[p] = power
        def base(i):
            sign = 1
            for p, power in factors.items():
                digit = (i % power)//(power//p)
                if digit >= (1 if p == 2 else (p+3)//2):
                    sign = -sign
            return sign
        for shift in (0, 1, m//2, m-1):
            def sigma(i, j):
                return base(i) if 2*j < 3 else base(shift-i)
            for j in range(-2, 6):
                for i in range(m):
                    assert sigma(i, j) == sigma(shift-i, 3-j)
                for p in factors:
                    step = m//p
                    for i in range(step):
                        assert sum(sigma(i+k*step, j) for k in range(p)) % 3 == 0
    print("Free-layer sign samples", 13*4*8)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the checks are enabled.")
    check_widths()
    check_reassembly()
    check_orbit()
    check_totients()
    check_four_angles()
    check_free_signs()
    check_angular()
