"""Exact lattice tests for the hexagon. Run alone or use --emit for lattice.cpp."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import gcd, isqrt
import sys

# a + b*rho, rho = exp(pi*i/3)
ROOTS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
ZERO = (0, 0)
MINUS = (-1, 0)


def add(z, w):
    return z[0] + w[0], z[1] + w[1]


def mul(z, w):
    a, b = z
    c, d = w
    return a * c - b * d, b * c + (a + b) * d


def bar(z):
    return z[0] + z[1], -z[1]


def norm(z):
    return z[0] ** 2 + z[0] * z[1] + z[1] ** 2


def mod(z, k):
    return z[0] % k, z[1] % k


def size(z):
    x, y = z
    return max(abs(2*x + y), abs(x + 2*y), abs(x - y))


def compose(n):
    for i in range(n + 1):
        for j in range(n - i + 1):
            yield i, j, n - i - j


def fourier(c, r):
    z = ZERO
    for i, m in enumerate(c):
        z = add(z, mul((m, 0), ROOTS[(r*i) % 6]))
    return z


def count_profiles():
    entries = []
    for ev, od in product(compose(3), repeat=2):
        c = tuple(v for t in zip(ev, od) for v in t)
        entries.append((fourier(c, -1), fourier(c, -2), c))
    assert len({a for a, _, _ in entries}) == 37

    profiles = defaultdict(list)
    for (a, r, c), (b0, s0, d) in product(entries, repeat=2):
        b, s = bar(b0), bar(s0)
        if norm(r) != norm(s):
            continue
        lam = None
        if r != ZERO:
            lam = tuple(Fraction(z, norm(r)) for z in mul(s, bar(r)))
        profiles[lam].append((a, b, c + d))
    for lam in profiles:
        if lam is not None:
            profiles[lam] += profiles[None]
    sizes = sorted(len({(a, b) for a, b, _ in data}) for data in profiles.values())
    assert sizes == [49] + [61]*6 + [253]*3 + [265]*3
    return profiles


def samples(alpha, den):
    """Collect regular fibers. Add their dihedral images only when counting residues."""
    k = norm(alpha)
    bound = isqrt(k) + 3
    cells = []
    for z in (bar(alpha), alpha):
        pts = []
        for u in product(range(-bound, bound+1), repeat=2):
            w = mul(z, u)
            if size(w) <= k + 4 * bound:
                pts.append((u, w[0] * den, w[1] * den))
        cells.append((z, pts))
    residues, representatives = set(), {}
    for i in range(den // 2 + 1):
        for j in range(min(i, den - 2*i) + 1):
            y = (i, j)
            data = []
            for z, pts in cells:
                p, q = mul(z, y)
                # A strict interior count of k certifies a regular sample.
                fiber = [u for u, a, b in pts if size((a+p, b+q)) < den*k]
                if len(fiber) != k:
                    break
                data.append(fiber)
            if len(data) != 2:
                continue
            s = tuple(map(sum, zip(*(data[0] + data[1]))))
            w = mod(mul((6, 0), s), k)
            if w in residues:
                continue
            representatives[w] = data
            for root in ROOTS:
                residues.add(mod(mul(root, w), k))
                residues.add(mod(mul(root, bar(w)), k))
            if len(residues) > 265:
                return residues, representatives
    return residues, representatives


def possible(k, residues, profiles):
    coeffs = sorted({(a, b) for a, b, _ in profiles})
    if len(coeffs) < len(residues):
        return
    for u in product(range(k), repeat=2):
        if u > mod(mul(MINUS, u), k):
            continue
        values = {mod(add(mul(a, u), mul(b, bar(u))), k) for a, b in coeffs}
        if residues <= values:
            yield u


def emit(alpha, u, cases, profiles):
    k = norm(alpha)
    # Represent the shifts D with positive sign by H cap Lambda.
    cells = [v for v in product(range(-k, k+1), repeat=2)
             if size(mul(bar(alpha), v)) <= k]
    assert len(cells) == k
    choices = defaultdict(list)
    for a, b, c in profiles:
        choices[mod(add(mul(a, u), mul(b, bar(u))), k)].append(c)
    print(*alpha, *u)
    for v in cells:
        print(*v)
    print(len(cases))
    for w in sorted(cases, key=lambda z: (len(choices[z]),
                               -min(max(c) for c in choices[z]))):
        print(len(choices[w]))
        for fiber in cases[w]:
            print(*(x for v in fiber for x in v))
        for c in choices[w]:
            print(*c)


def main():
    output = sys.argv[1:] == ["--emit"]
    profiles = count_profiles()
    total = 0
    counts = {}
    for a in range(2, isqrt(265) + 1):
        for b in range(1, a):
            alpha = a, b
            k = norm(alpha)
            if k <= 7 or k > 265 or k % 3 == 0 or gcd(a, b) != 1:
                continue
            total += 1
            residues, cases = samples(alpha, 211 if k == 31 else 47)
            assert len(residues) > 49
            for lam, data in profiles.items():
                if lam is not None and lam not in ROOTS:
                    assert not list(possible(k, residues, data))
            survivors = list(possible(k, residues, profiles[MINUS]))
            if survivors:
                counts[k] = len(survivors)
                if output:
                    for u in survivors:
                        emit(alpha, u, cases, profiles[MINUS])
            if not output:
                print(a, b, k, len(residues), len(survivors))
    assert counts == {13: 26, 19: 8}
    if not output:
        print("primitive pairs", total, "remaining centroid classes", counts)


if __name__ == "__main__":
    main()
