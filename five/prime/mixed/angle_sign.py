"""Certify a sign change away from 1+2*cos(x)=0, for a continuum of slopes.

All comparisons use integers. See 角差变号.md for the error bounds and the
two neighborhoods treated by rescaling. This script never takes a side count.
"""

from functools import lru_cache
from collections import Counter

SCALE = 10**15
PI = 3141592653589793
STEP = 12
SLACK = 10**6


@lru_cache(maxsize=None)
def reduced_cos(a, b):
    # 0 <= a/b <= 1, argument in units of pi.
    if not 0 <= a <= b:
        raise ArithmeticError((a, b))
    x = PI * a // b
    t = SCALE
    s = t
    for k in range(1, 14):
        t = -(t * x * x // (SCALE * SCALE * (2 * k - 1) * (2 * k)))
        s += t
    return s


def cospi(a, b):
    z = a % (2 * b)
    return reduced_cos(min(z, 2 * b - z), b)


def band(k):
    # Consecutive closed intervals, allowing nonzero values at endpoints.
    width = (STEP // 3) if k % 2 else (2 * STEP // 3)
    return range(max(0, k * STEP - width), k * STEP + width + 1)


def pair(xs, values):
    pos = neg = False
    for x in xs:
        y, error = values(x)
        pos |= y > error + SLACK
        neg |= y < -error - SLACK
        if pos and neg:
            return True
    return False


def cover():
    checked = Counter()
    extras = Counter()

    def box(i, j, d):
        # c,l are within 1/d of i/d,j/d.
        if abs(i - j) > d // 2 + 2:
            checked["outside"] += 1
            extras[d] += 1
            return
        if 64 * (max(i, j) + 1) <= d:
            checked["origin"] += 1
            extras[d] += 1
            return
        if 50 * (max(abs(i - d // 2), abs(j - d)) + 1) <= d:
            checked["near"] += 1
            extras[d] += 1
            return

        def values(x):
            s = (
                cospi(x, STEP)
                + cospi((i - d // 2) * x, d * STEP)
                + cospi((i + d // 2) * x, d * STEP)
                - cospi(j * x, d * STEP)
            )
            return SCALE + 2 * s, 19 * SCALE * x // (d * STEP)

        for k in range(80):
            if pair(band(k), values):
                checked[d, k] += 1
                return
        if d >= 4096:
            raise ArithmeticError("uncovered", i, j, d)
        for a in [-1, 1]:
            for b in [-1, 1]:
                box(2 * i + a, 2 * j + b, 2 * d)

    for i in range(1, 9 * 32, 2):
        for j in range(1, 8 * 32, 2):
            box(i, j, 64)
    by_d = Counter()
    largest = 0
    for t, v in checked.items():
        if isinstance(t, tuple):
            by_d[t[0]] += v
            largest = max(largest, t[1])
    for t in ("outside", "origin", "near"):
        print(t, checked[t])
    print("closed boxes by denominator", sorted(by_d.items()))
    print("maximum band index", largest)
    # Every square of side 2/d contributes 4/d^2 to area.
    area = sum(v * (4096 // d) ** 2 for d, v in by_d.items())
    area += sum(v * (4096 // d) ** 2 for d, v in extras.items())
    if area != 144 * 128 * (4096 // 64) ** 2:
        raise ArithmeticError("area", area)
    print("full rectangle area units", area)


def boundary():
    # m=max(|c-1/2|,|l-1|), normalized direction (u,v) modulo simultaneous sign.
    # At the selected central phase, grid covers the other coordinate to 1/128.
    d = 128
    count = 0
    for k in range(-d + 1, d, 2):
        for u, v in [(d, k), (k, d)]:

            def try_phase(a, interval):
                def values(x):
                    # s=a*pi/4, t=x*pi/12
                    z = 4 * d * x
                    b = 4 * d * STEP
                    f = (
                        cospi(x, STEP)
                        + cospi(z + STEP * a * u, b)
                        + cospi(STEP * a * u, b)
                        - cospi(z + STEP * a * v, b)
                    )
                    return SCALE + 2 * f, 6 * SCALE // 5

                return pair(band(interval) if interval else range(-8, 9), values)

            if not any(try_phase(a, i) for a in range(1, 9) for i in (0, 1)):
                raise ArithmeticError("normalized direction", u, v)
            count += 1
    print("normalized boundary intervals", count)


if __name__ == "__main__":
    cover()
    boundary()
