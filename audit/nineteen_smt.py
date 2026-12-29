"""Independent local systems for five/nineteen/末轮.md, sections 3 to 6.

Run with Python 3.11+ and z3-solver. No original search code, coefficient
tables, price certificates or subdivision logs are read. This checks the
stated local necessary conditions, not the reduction from planar geometry.
"""
import argparse
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import factorial
import z3 as z


def require(value, detail):
    if not value:
        raise ValueError(detail)


def disk(r):
    for i in range(-r, r + 1):
        for k in range(-r, r + 1):
            if abs(i + k) <= r:
                yield i, k


def model():
    s = z.SolverFor('QF_LRA')
    return s


def orbit(s, r, name, rule, positive=False, control=False):
    """Use a separate covering lattice per source. Leave the outside free."""
    @lru_cache(None)
    def v(i, k, e):
        return z.Bool(f'{name}_{i}_{k}_{e}')

    for i, k in disk(r):
        left = [v(i - 1, k, 1), v(i, k - 1, 1), v(i, k, -1)]
        right = [v(i + 1, k, -1), v(i, k + 1, -1), v(i, k, 1)]
        for row in (left, right):
            s.add(*(z.Or(z.Not(a), z.Not(b)) for a, b in combinations(row, 2)))
        s.add(z.Or(left) == z.Or(right))
        if i == k == 0:
            s.add(z.Or(left))
    if positive:
        s.add(v(0, 0, 1))
    for i, k in disk(r + 1):
        for e in (1, -1):
            if control:
                s.add(v(i, k, e) == ((i - k) % 3 == 0))
            # Each column places three points, including outside the patch.
            conditions = rule(i, k, e, ((i, k), (i + e, k), (i, k + e)))
            if conditions:
                s.add(z.Implies(v(i, k, e), z.And(conditions)))


def reject(s, name, *key):
    result = s.check()
    print(name, *key, result, flush=True)
    if result == z.unknown:
        raise RuntimeError((name, key, s.reason_unknown()))
    require(result == z.unsat, (name, key, result))


def labelled(j, a, b, t, i, k, e, points, alpha, beta, tau):
    """The Y source. Include equality in the boundary sign tests."""
    rules = []
    for h, u in points:
        mark = (a*h - b*u + 9) % 19 - 9
        d = h*alpha - u*beta
        if mark == 0:
            if (h-u) % 6:
                return [False]
            rules.append(d == 0)
        if j == 1 and mark == 1:
            return [False]
        if (j == 1 and mark == 2) or (j == 0 and abs(mark) == 1):
            rules.append(mark*d >= 0)
    w = (e*(2*(a*i - b*k) - j) - t + 19) % 38 - 19
    if abs(w) < 8:
        return [False]
    if abs(w) == 8:
        rules.append(w*(e*(i*alpha - k*beta) - tau) >= 0)
    return rules


def price(j, t):
    # No prices needed. Use the full patch through radius 11, with the
    # original zero-label congruence and strictly positive errors.
    s = model()
    a, b, dt = z.Reals('da db dt')
    s.add(a > 0, b > 0)

    def rule(i, k, e, points):
        return labelled(j, 3, 7, t, i, k, e, points, a, b, dt)
    orbit(s, 9, 'price', rule)
    reject(s, 'price', j, t)


def stride(lo, hi, d, step):
    # Multiply all positions by 32. A necessary condition is that the
    # allowed error interval reaches outside the forbidden arc.
    s = model()
    original = step is None
    x = 0 if original else 11
    width = 32//d
    l, r = (-1, 1) if original else (-width, width if step else -width//2)
    t = z.Real('phase32')
    s.add(t >= lo, t <= hi)

    def rule(i, k, e, points):
        a = (x + 4*i - 8*k) % 19
        if e == 1 and ((original and a == 11) or (step and (i, k) == (2*step, step))):
            return [False]
        for h, u in points:
            mark = (x + 4*h - 8*u) % 19
            if mark == 1 or (step == 0 and mark in (0, 2)) or (original and mark == 0 and (h-u) % 6):
                return [False]
        low, high = sorted(e*(32*a - 16 + y) for y in (l, r))
        return [z.Or(low - t < 608*q - 128, high - t > 608*q + 128) for q in (-1, 0, 1)]

    orbit(s, 7, 'stride', rule, not original)
    reject(s, 'stride', lo, hi, 'initial' if original else step)


# Enclose sine and cosine by independent rationals. Verify the pi enclosure
# by Machin's identity, then apply Taylor's theorem on [0, pi/2].
M = 10**6


def trig():
    def arctan(d):
        return sum(Q((-1)**k, (2*k+1)*d**(2*k+1)) for k in range(22))
    p = 16*arctan(5) - 4*arctan(239)
    err = Q(16, 45*5**45) + Q(4, 45*239**45)
    lo = Q(3141592653589793, 10**15)
    require(lo < p-err and p+err < lo+Q(1, 10**15), 'pi')
    table = []
    for j in range(38):
        h = min(j, 38 - j)
        y = min(h, 19 - h) * lo / 19
        pair = []
        for k in (0, 1):
            a = sum((-1)**i*y**(2*i+k)/factorial(2*i+k) for i in range(10))
            n = round(M*a)
            bound = Q(1, 10**15) + 2*y**20/factorial(20)
            require(abs(Q(n, M)-a)+bound < Q(1, M), 'trig')
            pair.append(n)
        c, s = pair
        table.append((c if h <= 9 else -c, s if j <= 19 else -s))
    return table


CS = trig()

def tangent(j, a, b, t, radius, m, full):
    # Use M instead of the 2^18 scale and an exact rational error term
    # rounded upwards. Every trigonometric coefficient is within 1/M.
    s = model()
    xi, y, da, db, dt = z.Reals('xi y da db dt')
    s.add(xi >= 0, 100*xi <= 32, 100*y >= -26, 100*y <= 26)
    for v, n in ((da, 4), (db, 4), (dt, 2)):
        s.add(v >= -n*M, v <= n*M)
    if a == 1:
        s.add(da >= 0, 7*da == db)
    for sign in (-1, 1):
        s.add(CS[8][0] + sign*CS[8][1]*y + 4 >= CS[4][0]*xi)

    def projection(n, outer, sign=1):
        c, u = CS[n % 38]
        return c + sign*u*y if outer else c*xi

    def source(g, is_x):
        @lru_cache(None)
        def image(e, target_x, i, k, h):
            offset = (2*a*i - 2*b*k + h*t)
            length = Q(abs(i)+abs(k), 2048) + Q(abs(h), m)
            require(length <= Q(1, 25), length)
            # Either projected translation has error < 2 units.
            limit = 4 - int((-3*M*length)//1)
            inequalities = []
            for sign in (-1, 1):
                n = e*g + sign
                diff = projection(n+offset, target_x) - projection(n, is_x, e)
                inequalities.append(diff + sign*(i*da-k*db+h*dt) <= limit)
            return z.And(inequalities)

        def rule(i, k, e, points):
            conditions = [] if is_x else labelled(j, a, b, t, i, k, e, points, da, db, dt)
            if any(c is False for c in conditions):
                return [False]
            conditions += [image(1, False, p, q, int(is_x)) for p, q in points]
            conditions.append(image(e, True, e*i, e*k, e-1 if is_x else -1))
            return conditions
        orbit(s, radius, 'X'+str(g) if is_x else 'Y', rule, is_x)

    # Every retained source is required by the manuscript. Dropping entire
    # source orbits only relaxes the system. Keep the common variable bounds
    # derived from the forced X columns even when testing Y alone.
    reduced = {0: (-8, 8), 34: (), 36: (8,), 35: (), 3: (-8, 0, 8), 19: (-8, 8)}
    if not full:
        s.set('smt.arith.solver', 2)
    source(-j, False)
    for g in (range(-8, 9, 2) if full else reduced[t]):
        source(g, True)
    reject(s, 'projection', j, a, b, t, radius, m)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--all-sources', action='store_true',
                        help='Use Y and all nine X sources with the default arithmetic solver')
    args = parser.parse_args()
    print('Z3', z.get_version_string())
    if not args.all_sources:
        print('Reduced projection systems, arithmetic solver 2')
    s = model()
    orbit(s, 9, 'test', lambda *_: [], True, True)
    require(s.check() == z.sat, 'periodic control')
    print('Periodic control sat', flush=True)
    for j, t in [(0, 0), (1, 1), (1, -1)]:
        price(j, t)
    for lo, hi, d in [(-20, 40, 4), (40, 44, 8), (44, 49, 4)]:
        for step in ([None, -1, 1, 0] if lo < 44 else [None, -1, 0]):
            stride(lo, hi, d, step)
    for params in [(0, 1, 7, 0, 5, 2048), (0, 3, 6, 34, 4, 2048),
                   (0, 3, 6, 36, 5, 2048), (1, 3, 6, 35, 3, 2048),
                   (1, 4, 8, 3, 3, 1024), (1, 7, 8, 19, 3, 2048)]:
        tangent(*params, full=args.all_sources)
    print('Verified 20 local contradictions')


if __name__ == '__main__':
    main()
