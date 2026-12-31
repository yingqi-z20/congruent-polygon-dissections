"""Independent continuous sign check using Arb on a different subdivision."""

from flint import arb, ctx
from functools import lru_cache
from collections import Counter
import math

ctx.prec = 96


@lru_cache(None)
def grid(k):
    left = 3 * k - 1 if k % 2 else 3 * k - 2
    right = 6 * k - left
    return [(i / 18, arb(i) / 18) for i in range(left * 6, right * 6 + 1)]


def check(k, c, l, d, offset=None):
    # x/pi, c and l. The floating evaluations only propose two points.
    L = math.pi * l
    C = math.pi * c
    if offset is None:
        fun = lambda x: (
            1
            + 2 * math.cos(math.pi * x)
            - 2 * math.cos(L * x)
            + 4 * math.cos(math.pi * x / 2) * math.cos(C * x)
        )
    else:
        u, v, r, s = offset
        fun = lambda x: (
            1
            + 2 * math.cos(math.pi * x)
            - 2 * math.cos(math.pi * (x + s * v))
            + 4 * math.cos(math.pi * x / 2) * math.cos(math.pi * (x / 2 + s * u))
        )
    scores = [(fun(x), i) for i, (x, _) in enumerate(grid(k))]
    low, hl = min(scores)
    high, hh = max(scores)
    if low >= 0 or high <= 0:
        return False

    def arb_value(x):
        if offset is None:
            arg1 = x * arb(l, 1 / d)
            arg2 = x * arb(c, 1 / d)
        else:
            arg1 = x + arb(v, r[1]) * s
            arg2 = x / 2 + arb(u, r[0]) * s
            # The error from rounding k and the term involving m*x.
            bound = arb(0, 1) / 50 * (1 + abs(x))
            arg1 += bound
            arg2 += bound
        return (
            1
            + 2 * x.cos_pi()
            - 2 * arg1.cos_pi()
            + 4 * (x / 2).cos_pi() * arg2.cos_pi()
        )

    return arb_value(grid(k)[hh][1]) > 0 and arb_value(grid(k)[hl][1]) < 0


def main():
    boxes = [(i, j, 16) for i in range(1, 72, 2) for j in range(1, 64, 2)]
    used = Counter()
    total = 0
    while boxes:
        i, j, d = boxes.pop()
        c, l = i / d, j / d
        if abs(c - l) > 0.5 + 2 / d:
            st = "outside"
        elif max(c, l) + 1 / d <= 1 / 64:
            st = "zero"
        elif 50 * (max(abs(c - 0.5), abs(l - 1)) + 1 / d) <= 1:
            st = "near"
        elif any(check(k, c, l, d) for k in range(101)):
            st = "sign"
        else:
            if d >= 8192:
                raise ValueError("pending", i, j, d)
            boxes.extend(
                (2 * i + a, 2 * j + b, 2 * d) for a in (-1, 1) for b in (-1, 1)
            )
            continue
        used[st] += 1
        total += (8192 // d) ** 2
    if total != 18 * (8192 // 2) ** 2:
        raise ValueError("area", total)
    print("checked rectangle", sorted(used.items()), "area units", total)
    n = 0
    for i in range(-256, 256, 2):
        f = (i + 1) / 256
        for u, v, r in [(1, f, (0.0, 1 / 256)), (f, 1, (1 / 256, 0.0))]:
            if not any(
                check(k, 0.0, 0.0, 0, (u, v, r, s / 8))
                for s in range(1, 17)
                for k in (0, 1)
            ):
                raise ValueError("boundary", u, v)
            n += 1
    print("direct interval check of rescaled directions", n)


if __name__ == "__main__":
    main()
