"""Interval duals for 18 <= l <= 36 degrees and 0 < U <= 2 degrees.
All computations after reading the integer weights are rational.
"""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, floor
from pathlib import Path
from check_far import R, check, exp_small, sine


@lru_cache(None)
def cosine(a):
    z = (90 + a) / 360
    k = floor(2 * z)
    i = z - Q(k, 2)
    return (-1) ** k * sine(i.denominator, i.numerator)


def limits(a, b):
    v = [cosine(a), cosine(b)]
    v += [(-1) ** j for j in range(ceil(a / 180), floor(b / 180) + 1)]
    return min(v) - Q(2, R), max(v) + Q(2, R)


@lru_cache(None)
def power(y, upper):
    # exp(-y). Round out before exponentiation to keep numbers small.
    check(y >= 0)
    if y >= 40:
        return Q(1, 2**40) if upper else Q(0)
    a = exp_small(-y / 64)[int(upper)]
    # Repeated squaring with directed rounding
    for _ in range(6):
        b = a * a * R
        a = Q(ceil(b) if upper else floor(b), R)
    return a


def rep(i, j):
    return (i, j) if i > 0 or (i == 0 and j >= 0) else (-i, -j)


def shifts(i, j):
    return [rep(i + h, j) for h in (-1, 0, 1)]


ROWS = [(i, j) for i in range(3) for j in range(-7 + i, 8 - i) if rep(i, j) == (i, j)]


def verify(box, t, w):
    a, b, c, d, e, f = box
    check(0 < t <= 4 and len(w) == len(ROWS))

    @lru_cache(None)
    def C(k):
        i, j = k
        y = 180 * (1 + i) + 90 * j
        return limits(y - i * b - max(j * c, j * d), y - i * a - min(j * c, j * d))

    @lru_cache(None)
    def dark(k):
        # d_theta = -cos(theta) / sin U. None denotes an infinite endpoint.
        i, j = k
        if i == 0 and j % 2:
            h = j * (-1) ** (j // 2)
            v = [h * limits(j * d, j * d)[0], h / limits(d, d)[0]]
            return min(v), max(v)
        lo, hi = C(k)
        small, big = limits(90 - d, 90 - c)
        low = -hi / big if hi <= 0 else (-hi / small if c > 0 else None)
        high = -lo / big if lo >= 0 else (-lo / small if c > 0 else None)
        return low, high

    def mult(lo, hi):
        return min(lo * e, lo * f), max(hi * e, hi * f)

    @lru_cache(None)
    def coeff(r, k, ext, up):
        lo, hi = dark(k)
        other = shifts(*k)
        # Each coefficient is exp(-t * max(gaps)). A lower bound
        # on every gap suffices to upper bound the coefficient.
        if up:
            bounds = [Q(0)]
            if ext:
                if hi is not None:
                    bounds.extend(mult(*C(s))[0] - hi for s in other)
            else:
                check(r in other)
                if lo is not None:
                    bounds.append(lo - mult(*C(r))[1])
                for s in other:
                    if s != r:
                        q = C(s)[0] - C(r)[1]
                        bounds.append(min(q * e, q * f))
        else:
            bounds = [Q(0)]
            if ext:
                if lo is None:
                    return Q(0)
                bounds.extend(mult(*C(s))[1] - lo for s in other)
            else:
                if hi is None:
                    return Q(0)
                bounds.append(hi - mult(*C(r))[0])
                for s in other:
                    if s != r:
                        q = C(s)[1] - C(r)[0]
                        bounds.append(max(q * e, q * f))
        return power(t * max(bounds), up)

    col = defaultdict(Q)
    for r, v in zip(ROWS, w):
        if v:
            i, j = r
            for k in shifts(*r):
                col[k] += v * coeff(r, k, False, v > 0)
            for h in (1, -1):
                k = rep(i, j + h)
                col[k] += v * coeff(r, k, True, v > 0)
    margin = sum(w) - sum(max(0, s) for s in col.values())
    check(margin > 0, box, t, float(margin))
    return margin


def main():
    src = Path(__file__).with_name("small_weights.txt")
    lines = iter(src.read_text().splitlines())
    bounds = []

    def run(box):
        flag, *w = map(int, next(lines).split())
        if flag < 0:
            check(-3 <= flag and not w)
            i = 2 * (-1 - flag)
            mid = (box[i] + box[i + 1]) / 2
            run(box[: i + 1] + (mid,) + box[i + 2 :])
            run(box[:i] + (mid,) + box[i + 1 :])
        else:
            bounds.append(verify(box, Q(flag, 4), w))

    check(limits(Q(56), Q(56))[0] > Q(1, 2))
    run(tuple(map(Q, (18, 36, 0, 2, 0, 2))))
    check(next(lines, None) is None)
    print("rows", len(ROWS), "leaves", len(bounds), "margin >=", floor(min(bounds)))


if __name__ == "__main__":
    main()
