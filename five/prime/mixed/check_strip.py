"""Finite ends of the period-six deletion in 半圈短步.md."""

from collections import Counter
from fractions import Fraction

from axes_mod2 import solutions
from check_axes import nearest


def check():
    for h, y, delta in ((120, 1, 4), (126, -2, -3), (126, -2, -2)):
        k = h // 2
        b = k + y
        assert b % 6 == 1
        gaps = Counter()
        for c, d, B in solutions(h, 1, b, delta % h):
            assert c and d and B
            g = max((v - B[i - 1]) % h for i, v in enumerate(B))
            assert g <= 4
            gaps[g] += 1
        assert gaps
        print(h, y, delta, "by gap", sorted(gaps.items()))
    assert all(nearest(600, s) < Fraction(10, 21) for s in range(1, 6))


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Assertions required")
    check()
