"""Verify the open-angle exclusion in 半圈中段.md using exact fractions."""

from collections import Counter
from fractions import Fraction as F
from math import lcm

from check_large import Board, arrangement
from check_near_half import by_sums


R = 3
LEFT, RIGHT = F(1, 6), F(1, 4)
MID = (LEFT + RIGHT) / 2


def meets_short_row(i, j, w):
    sign = 1 - 2 * w
    return any(
        x == 0 and abs(y) == 2 for x, y in [(i, j), (i + sign, j), (i, j + sign)]
    )


def boundary(columns, lo, hi, slope, intercept):
    # Each column permits |T - (A*x+B) mod 2| < slope*x+intercept.
    # Keep both boundary lines whenever they meet the closed rectangle.
    lines = set()
    for _, a, b in columns:
        for sign in [-1, 1]:
            d, e = a + sign * slope, b + sign * intercept
            l, r = sorted((d * lo + e, d * hi + e))
            for k in range(-(r // 2), (2 - l) // 2 + 1):
                lines.add((d, e + 2 * k))
    return lines


def cover(board):
    columns = []
    for idx, (i, j, w) in enumerate(board.keys):
        avoid = meets_short_row(i, j, w)
        assert avoid == any(x == 0 and abs(y) == 2 for x, y, _ in board.inc[idx])
        if not avoid:
            columns.append((idx, (1 - 2 * w) * 2 * i, (1 - j) % 2))
    all_masks = set()
    for lo, hi, slope, intercept in [
        (LEFT, MID, 2, F(1, 2) - 2 * LEFT),
        (MID, RIGHT, -2, F(1, 2) + 2 * RIGHT),
    ]:
        lines = boundary(columns, lo, hi, slope, intercept)
        counts = Counter()
        for x, t in arrangement(lines, lo, hi, F(0), F(2)):
            radius = slope * x + intercept
            assert radius == F(1, 2) + 2 * min(x - LEFT, RIGHT - x)
            # Convert to integers independently at each arrangement sample.

            n = lcm(x.denominator, t.denominator, radius.denominator)
            A, T, L = map(int, (n * x, n * t, n * radius))
            mask = sum(
                1 << idx
                for idx, a, b in columns
                if abs((T - a * A - b * n + n) % (2 * n) - n) < L
            )
            counts[mask] += 1
        print(
            "range",
            lo,
            hi,
            "lines",
            len(lines),
            "points",
            sum(counts.values()),
            "masks",
            len(counts),
        )
        all_masks.update(counts)
    return all_masks


def main():
    assert __debug__
    board = Board(R)
    masks = cover(board)
    for mask in sorted(masks):
        allowed = {point for i, point in enumerate(board.keys) if (mask >> i) & 1}
        assert not board.sat(mask, False), mask
        assert not by_sums(R, allowed, False), mask
    assert not board.limits
    print(
        "radius",
        R,
        "distinct masks",
        len(masks),
        "solvers 2 limits",
        board.limits,
        "open 0",
    )


if __name__ == "__main__":
    main()
