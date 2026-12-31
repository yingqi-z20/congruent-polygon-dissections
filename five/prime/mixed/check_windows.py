"""Rigorously verify angle_windows.cpp proposals, using only integers by default."""

from collections import Counter
from functools import lru_cache
from math import lcm
from fractions import Fraction as R
from pathlib import Path

G = 192
S = 10**15
PI = 3141592653589793


def require(ok, *details):
    if not ok:
        raise ValueError(details)


@lru_cache(None)
def trig(a, b):
    require(0 <= a <= b)
    x = PI * a // b
    y = t = S
    for k in range(1, 14):
        t = -(t * x * x // (S * S * (2 * k - 1) * (2 * k)))
        y += t
    return y


def C(a, b):
    z = a % (2 * b)
    return trig(min(z, 2 * b - z), b)


def sign_int(q, e, b):
    f = S + 2 * (C(q[0], b) + C(q[1], b) + C(q[2], b) - C(q[3], b))
    require(abs(f) * b > 2 * (PI + 1) * sum(e) + 10**6 * b, "sign", q, e, b)
    return f > 0


def sign_ball(q, e, b):
    from flint import arb

    c = [(arb(x, r) / b).cos_pi() for x, r in zip(q, e)]
    v = 1 + 2 * (c[0] + c[1] + c[2] - c[3])
    require(v > 0 or v < 0, "ball", q, e, b)
    return v > 0


def check(p, q, r, b, sign):
    # All locations and radii are in pi/b units, r applies throughout.
    require(min(r) >= 0 and b > 0)
    require(sign(p, r, b) != sign(q, r, b), "same sign", p, q, r, b)
    for i in range(3):
        # Distance of the midpoint to 1 and +/-2/3 modulo 2.
        a = (p[i] + q[i]) % (4 * b)
        a = min(a, 4 * b - a)
        radius = abs(q[i] - p[i]) + 2 * r[i]
        require(
            min(3 * (2 * b - a), abs(3 * a - 4 * b)) > 3 * radius,
            "angle",
            p,
            q,
            r,
            b,
            i,
        )


def rational(p, q, r, sign):
    b = lcm(*(v.denominator for v in p + q + r))

    def scale(vec):
        return [int(z * b) for z in vec]

    check(scale(p), scale(q), scale(r), b, sign)


def verify(lines, sign):
    windows = {}
    near = set()
    fast = set()
    counts = Counter()
    for line in lines:
        label, x, y, n, a, b = line.split()
        i, j, m, x1, x2 = map(int, (x, y, n, a, b))
        require(x1 < x2, line)
        lo, hi = R(x1, G), R(x2, G)
        if label == "C":
            require(x1 >= 0 and (i, j, m) not in windows and m > 0, line)
            windows[i, j, m] = x1, x2
            counts[m] += 1
        elif label == "B":
            require(-2 <= lo < hi <= 2 and 1 <= m <= 192 and (i, j) not in near, line)
            u, v, t = R(i, 1024), R(j, 1024), R(m, 24)
            d = (1 + max(abs(lo), abs(hi))) / 150
            w = d + (t / 1024 if abs(i) != 1024 else 0)
            z = d + (t / 1024 if abs(j) != 1024 else 0)

            def loc(x):
                return [x, t * u, x + t * u, x + t * v]

            rational(loc(lo), loc(hi), [0, w, w, z], sign)
            near.add((i, j))
        elif label == "T":
            require(j == 0 and i not in fast and hi - lo <= 1 and 1 <= m <= 96, line)
            t = R(m, 48)
            g = R(i, 256)
            e = R(1, 32)
            w = (t + e) / 256

            def loc(y):
                return [t, y + g * t, y + (1 + g) * t, y]

            rational(loc(lo), loc(hi), [e, w + abs(g) * e, w + abs(1 + g) * e, 0], sign)
            fast.add(i)
        else:
            raise ValueError(line)
    require(fast == set(range(-255, 0, 2)), "tail")
    grid = set(range(-1023, 1024, 2))
    require(near == {(i, 1024) for i in grid} | {(1024, i) for i in grid}, "near")
    print("rescaled directions", len(near), "large frequency intervals", len(fast))
    leaves = Counter()

    def cover(i, j, d):
        if abs(i - j) > d // 2 + 2:
            leaves["outside"] += 1
            return
        if max(i, j) + 1 <= d // 64:
            leaves["origin"] += 1
            return
        if 150 * (max(abs(i - d // 2), abs(j - d)) + 1) <= d:
            leaves["corner"] += 1
            return
        key = (i, j, d)
        if key in windows:
            a, b = windows.pop(key)

            def point(x):
                return [d * x, (i - d // 2) * x, (i + d // 2) * x, j * x]

            # At each endpoint the error radii for the last three entries are x.
            require(
                sign(point(a), [0, a, a, a], G * d)
                != sign(point(b), [0, b, b, b], G * d),
                key,
            )
            for h in (d, i - d // 2, i + d // 2):
                # h=d is the fixed first entry. Since i is odd, no other h equals d.
                slack = 0 if h == d else b
                y = (h * (a + b)) % (4 * d * G)
                y = min(y, 4 * d * G - y)
                require(
                    min(3 * (2 * d * G - y), abs(3 * y - 4 * d * G))
                    > 3 * (abs(h) * (b - a) + 2 * slack),
                    key,
                    h,
                )
            leaves["sign"] += 1
            return
        require(d < 16384, "missing square", key)
        for u in (-1, 1):
            for v in (-1, 1):
                cover(2 * i + u, 2 * j + v, 2 * d)

    for i in range(1, 97 * 16, 2):
        for j in range(1, 96 * 16, 2):
            cover(i, j, 32)
    require(not windows, "unused", len(windows))
    print("central denominators", sorted(counts.items()))
    print(
        "leaves",
        sorted(leaves.items()),
        "total witnesses",
        len(near) + len(fast) + leaves["sign"],
    )


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    parser.add_argument("--arb", action="store_true")
    args = parser.parse_args()
    if args.arb:
        from flint import ctx

        ctx.prec = 128
    print("Arb" if args.arb else "integer")
    with args.path.open() as f:
        verify(f, sign_ball if args.arb else sign_int)
