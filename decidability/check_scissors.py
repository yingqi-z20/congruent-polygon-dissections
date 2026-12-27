"""Cross-check scissors.py using an exact sweep of a discrete torus.

The sweep never tests the formula. It finds the gcd of the number of orbit
points in the polygon over all open cells of a unit fundamental domain.
"""
from collections import defaultdict
from fractions import Fraction as F
from math import ceil, floor, gcd

from scissors import admissible, scaled


def orbit_gcd(n, a, b, d):
    """Coordinates are in basis (1,zeta), with zeta^2 = s*zeta-1."""
    s = {3: -1, 4: 0, 6: 1}[n]
    x, y = F(a, d), F(b, d)
    events = {F(0), F(1)}
    lines = []
    for _ in range(n):
        u, v = -y, x+s*y
        events.add(x % 1)
        if x != u:
            slope = (v-y)/(u-x)
            start, end = sorted((x, u))
            for col in range(floor(start), ceil(end)):
                lo = max(start-col, F(0))
                hi = min(end-col, F(1))
                intercept = y+slope*(col-x)
                lines.append((lo, hi, slope, intercept, 1 if x < u else -1))
        x, y = u, v

    def crossings(lo, hi, slope, intercept):
        if lo >= hi or not slope:
            return
        low, high = sorted((lo*slope+intercept, hi*slope+intercept))
        for j in range(floor(low)+1, ceil(high)):
            events.add((j-intercept)/slope)

    for i, (lo, hi, s, t, _) in enumerate(lines):
        crossings(lo, hi, s, t)
        for l, h, u, v, _ in lines[:i]:
            crossings(max(lo, l), min(hi, h), s-u, t-v)
    events = sorted(events)
    g = 0
    cells = 0
    for x1, x2 in zip(events, events[1:]):
        x = (x1+x2)/2
        jumps = defaultdict(int)
        count = 0
        for lo, hi, s, t, sign in lines:
            if lo < x < hi:
                y = s*x+t
                count -= sign*ceil(y)
                if y % 1:
                    jumps[y % 1] += sign
        for y in [F(0)]+sorted(jumps):
            count += jumps[y]
            if count < 0:
                raise ArithmeticError((n, a, b, d, x, y, count))
            g = gcd(g, count)
            cells += 1
    if g <= 0:
        raise ArithmeticError("no positive cell")
    return g, cells


def check():
    cases = cells = comparisons = 0
    for n in (3, 4, 6):
        for a in range(-3, 4):
            for b in range(-3, 4):
                for d in range(1, 5):
                    if a == b == 0 or gcd(a, b, d) != 1:
                        continue
                    g, c = orbit_gcd(n, a, b, d)
                    cases += 1
                    cells += c
                    for k in range(1, max(10, g+2)):
                        if admissible(n, k, (a, b), d) != (g % k == 0):
                            raise ArithmeticError((n, a, b, d, k, g))
                        comparisons += 1
    simplified = 0
    for n in range(3, 57):
        for m in range(1, 13):
            for k in range(1, 21):
                expect = scaled(n, k, m)
                if (admissible(n, k, (m,)) != expect or
                    admissible(n, k, (0, 0, -3*m), 3) != expect):
                    raise ArithmeticError(("scale", n, m, k))
                simplified += 1
    # The modulus-2 term matters. The ordinary edge condition alone passes.
    if admissible(5, 2, (2,)) or not admissible(5, 2, (4,)):
        raise ArithmeticError("parity example")
    return dict(polygons=cases, open_cells=cells, orbit_tests=comparisons,
                scaled_tests=simplified)


if __name__ == "__main__":
    print(check())
