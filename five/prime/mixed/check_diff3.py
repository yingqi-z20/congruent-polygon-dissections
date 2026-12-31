"""The two orientations when b-a has order three. No rounding."""

from fractions import Fraction
from itertools import pairwise
from functools import lru_cache
from check_large import Board


def run(e, R=9):
    boards = [Board(r) for r in range(1, R + 1)]
    for b in boards:
        b.budget = 1000000
        b.sat = lru_cache(100000)(b._sat)
    cuts = sorted(
        {Fraction(k, d) for d in range(1, 4 * R + 5) for k in range((3 - e) * d + 1)}
    )
    counts = [0] * R
    for lo, hi in pairwise(cuts):
        a = lo.numerator + hi.numerator
        d = lo.denominator + hi.denominator

        # x=a/d is strictly inside this interval. Enumerate the open y cells
        # (r/d,(r+1)/d), grouping cells with the same two sign masks.
        # The positive column is closed on the left, the negative column is
        # strictly between successive half-turns since f is non-integral.
        def masks(board):
            x = 0
            y = 0
            segs = [0] * (6 * d)
            for u, (i, j, m) in enumerate(board.keys):
                k = ((i - j) * a - 2 * e * j * d) % (6 * d)
                if k < 3 * d:
                    x |= 1 << u
                if k > 3 * d or (k == 0 and not m):
                    y |= 1 << u
                if m:
                    segs[-k] |= 1 << u
                    segs[(3 * d - k) % (6 * d)] |= 1 << u
            return x, y, segs

        active = (1 << (6 * d)) - 1
        for n, board in enumerate(boards):
            x, y, segs = masks(board)
            new = 0
            left = 0
            for r in range(1, 6 * d + 1):
                k = segs[r] if r < 6 * d else -1
                if k:
                    group = ((1 << r) - (1 << left)) & active
                    if group and board.sat(x, True) and board.sat(y, True):
                        new |= group
                    x ^= k
                    y ^= k
                    left = r
            active = new
            if not active:
                counts[n] += 1
                break
        if active:
            print("open", e, a, d, active)
            return False
    print(e, "open x-intervals", len(cuts) - 1, "last radii", counts)
    print(
        "tests",
        [b.sat.cache_info().misses for b in boards],
        "timeouts",
        sum(b.limits for b in boards),
    )
    assert not any(b.limits for b in boards)
    return True


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Assertions required")
    for e in (1, 2):
        assert run(e)
