"""Arithmetic grid of order-nine candidates for the centred 3+2 search.
Compatible with Proposition V. The choices of scale are a sample only.
"""

from math import cos, pi, sqrt, atan2
from itertools import product
import sys
from math import gcd

r = complex(cos(2 * pi / 9), __import__("math").sin(2 * pi / 9))
w = r**3


def dirs(bound):
    for sigma, l in product((1, -1), range(3)):
        s = sigma * w**l
        for x, y in product(range(-bound, bound + 1), repeat=2):
            if x * x - x * y + y * y > bound**2:
                continue
            if sigma == 1 and (x + y) % 3 == 2:
                continue
            if sigma == -1 and (x + y) % 3 != 1:
                continue
            k = x + y * w
            h = s * (k.conjugate() - 1)
            T = (h + k * r) / (r - s)
            assert abs(T.real - 0.5) < 1.0e-10
            if 2 * x - y == 1:
                continue
            yield (sigma, l, x, y), T
    for h in range(3, 3 * bound + 1, 3):
        for j in range(1, h * bound + 1):
            if gcd(h, j) != 1:
                continue
            for k in [j, -j]:
                yield (0, 0, h, k), 0.5 + 1j * sqrt(3) * k / (2 * h)


def units(depth):
    a = 2 * cos(pi / 9)
    b = 2 * cos(2 * pi / 9)
    for i, j in product(range(-depth, depth + 1), repeat=2):
        if max(abs(i), abs(j), abs(i - j)) > depth:
            continue
        for n in (1, 2, 3, 5):
            yield (i, j, n), a**i * b**j * n


def gen(bound=2, depth=1, low=0.024, high=0.37):
    result = []
    d0 = (r - r.conjugate()) / (5 * abs(1 - r) ** 2)
    for info, T in dirs(bound):
        factor = 1 if info[0] != -1 else 4 * abs(2 * info[2] - info[3] - 1)
        for par, v in units(depth):
            for sign in (-1, 1):
                delta = d0 * sign / (factor * v)
                t = delta * T
                if abs(t) < low or abs(t) > high:
                    continue
                if abs(delta) < 0.032:
                    continue
                if info[0] == -1 and info[2:] == (1, 0) and info[1] == 0 and sign < 0:
                    continue
                p = [40, atan2(t.imag, t.real) * 180 / pi, abs(t), 0.0]
                # The label and scale give the exact expression, the
                # angle and length only serve the floating search.
                result.append((p, info, (*par, sign)))
    return result


if __name__ == "__main__":
    data = gen(*map(int, sys.argv[1:]))
    from collections import Counter

    print(
        len(data),
        Counter(l[0] for p, l, s in data),
        len(set((round(p[1], 7), round(p[2], 8)) for p, l, s in data)),
    )
