"""Closed rational interval test from 三顶点.md. All angles are multiples of pi."""

from fractions import Fraction as Q
from math import gcd


def merge(parts):
    result = []
    for a, b in sorted(parts):
        if a > b:
            continue
        if result and a <= result[-1][1]:
            result[-1] = result[-1][0], max(b, result[-1][1])
        else:
            result.append((a, b))
    return result


def intersect(aa, bb):
    return merge((max(a, c), min(b, d)) for a, b in aa for c, d in bb)


def choices(phi, lo, hi, g, sign):
    # Work with sign*T in [0,1]. sign*theta ranges in [-2,2].
    intervals = []
    for f in [phi, -phi]:
        a, b = sorted((sign * (f - lo), sign * (f - hi)))
        for shift in (-2, 0, 2):
            x, y = a + shift, b + shift
            # Asymmetric orbit.
            intervals.append((x - g, y + g))
            # Symmetric orbit. Use a closed relaxation for strict inequalities.
            if max(0, x) <= min(1, y):
                intervals.append((max(0, x) - Q(1, 2), min(1, y) + Q(1, 2)))
    return intersect([(0, 1)], intervals)


def check(p, h, s, beta, lo, hi, side, js=None):
    # Assumes the AP reductions and p prime.
    assert p >= 11 and p % 2 == 1 and 9 <= h < 3 * p and h % 3 == 0
    assert beta in (0, 1) and (not beta or h % 6 == 0)
    assert 0 <= lo <= hi <= 1 and side in (0, 1)
    assert gcd(s, h) == 1 and h < 4 * s < 2 * h
    a = Q(2 * s, h)
    g = Q(5 if beta else 3, h)
    ts = {1: [(0, 1)], -1: [(0, 1)]}
    for j in js if js is not None else range(side, p + 1, 2):
        assert j % 2 == side and 0 <= j <= p
        f = Q(j, p)
        if f <= max(a / 2, 1 - a):
            continue
        for sign in ts:
            ts[sign] = intersect(ts[sign], choices(f, lo, hi, g, sign))
    return not any(ts.values())


if __name__ == "__main__":
    for side, js in [(0, (18, 12, 28)), (1, (19, 13, 29))]:
        assert check(29, 75, 31, 0, Q(123, 256), Q(124, 256), side, js)
        print("p=29 h=75 s=31 beta=0 v=[123/256,124/256]", side, js, "excluded")
    # Direct comparisons for the short hand proof, with outward inequalities.
    a, g, lo, hi = Q(62, 75), Q(3, 75), Q(123, 256), Q(124, 256)
    assert max(a / 2, 1 - a) < Q(12, 29)
    assert g < Q(18, 29) - hi <= Q(19, 29) - lo < 1 - g
    assert g < 2 - Q(19, 29) - hi <= 2 - Q(18, 29) - lo < 1 - g
    assert 1 - Q(13, 29) - hi > g and Q(13, 29) < lo
    assert lo - Q(12, 29) > g
    assert 1 - Q(13, 29) - g > Q(1, 2)
    print("hand comparisons passed")
