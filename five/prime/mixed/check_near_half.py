"""The two small local tests for 半圈近六分之一.md. Only integer/rational arithmetic."""

from fractions import Fraction as F
from itertools import pairwise, product
from pathlib import Path

from check_large import Board


def by_sums(r, allowed, root):
    """Propagate row sums directly; on the outside only require disjointness."""
    rows = []
    for x, y in product(range(-r - 2, r + 3), repeat=2):
        if abs(x + y) <= r + 2:
            rows.append(
                (
                    (x, y),
                    [(x - 1, y, 0), (x, y - 1, 0), (x, y, 1)],
                    [(x + 1, y, 1), (x, y + 1, 1), (x, y, 0)],
                )
            )

    def solve(one, ban):
        while True:
            if one & ban:
                return False
            before = len(one) + len(ban)
            need = None
            for key, p, m in rows:
                active = [set(z) - ban for z in (p, m)]
                used = [one.intersection(z) for z in (p, m)]
                x, y = key
                if max(abs(x), abs(y), abs(x + y)) > r:
                    for valid, taken in zip(active, used):
                        if len(taken) > 1:
                            return False
                        if taken:
                            ban.update(valid - taken)
                    continue
                must = key == (0, 0) or any(used)
                if not must:
                    if not all(active):
                        ban.update(*active)
                    continue
                for valid, taken in zip(active, used):
                    if len(taken) > 1 or not valid:
                        return False
                    if taken:
                        ban.update(valid - taken)
                    elif len(valid) == 1:
                        one.update(valid)
                    elif need is None or len(need) > len(valid):
                        need = valid
            if before == len(one) + len(ban):
                break
        return need is None or any(solve(one | {x}, ban.copy()) for x in need)

    off = {v for _, p, m in rows for v in p + m if v not in allowed}
    return solve({(0, 0, 0)} if root else set(), off)


def test(board, r, pred, root):
    mask, allowed = 0, set()
    for u, key in enumerate(board.keys):
        if pred(*key):
            mask |= 1 << u
            allowed.add(key)
    outcome = board.sat(mask, root)
    assert not board.limits
    # Compare two independent ways to solve each local Boolean problem.
    assert outcome == by_sums(r, allowed, root), (mask, outcome)
    return outcome


def coarse(board):
    def trial(z, sign):
        def permit(i, j, m):
            return (sign * (2 * (i - 3 * j) + m * z)) % 12 <= 6

        return test(board, 2, permit, True)

    ok = [z for z in range(12) if all(trial(z, s) for s in (-1, 1))]
    print("coarse", ok)
    assert ok == [0, 1, 2, 8]


def sample(values, include=False):
    z = sorted(set(values))
    yield z[0] - 1
    if include:
        yield from z
    for a, b in pairwise(z):
        yield (a + b) / 2
    yield z[-1] + 1


def tip(board):
    # X = a - h/6, Y = b - h/2. Divide X,Y and signed T by |Y|.
    # For i a - j b = 0 or h/2 in the limit the cuts are T=-i X+j Y.
    lines = {(-i, j) for i, j, _ in board.keys if i % 3 == 0}
    assert (0, 0) in lines
    crossing = {F(d - b, a - c) for a, b in lines for c, d in lines if a > c}
    n = 0
    for y in (1, -1):
        # Intersections of t=a*x+b*y have abscissae y times the cuts at y=1.
        for x in sample({y * q for q in crossing}, True):
            for t in sample(a * x + b * y for a, b in lines):
                n += 1

                def trial(sign, x=x, y=y, t=t):
                    def permit(i, j, m):
                        k = sign * (i - 3 * j) % 6
                        if k in (0, 3):
                            shift = sign * (i * x - j * y + m * t)
                            assert not m or shift
                            return (shift >= 0) == (k == 0)
                        return k < 3

                    return test(board, 2, permit, True)

                assert not all(trial(s) for s in (1, -1)), (x, y, t)
    print("near zero", len(lines), "lines", len(crossing), "abscissae", n, "tests")


def nearest():
    board = Board(3)
    masks = {(0, 2), (3, -3), (3, -1)}
    for z, side in product((1, 4), (0, 1)):

        def permit(i, j, m, z=z, side=side):
            phase = 2 * (i - 3 * j) + (2 * m - 1) * z + 6 * side
            if abs(phase % 12 - 6) > 3:
                return False
            step = 1 - 2 * m
            for x, y in ((i, j), (i + step, j), (i, j + step)):
                if (x, y) in masks or (-x, -y) in masks:
                    return False
            return True

        assert not test(board, 3, permit, False)
        print("Y", z, side, "allowed", sum(permit(*k) for k in board.keys), "excluded")


def constants():
    # Bound 1/sqrt(h) by 1/24, 1/h by 1/600.
    x, y = F(1, 24), F(1, 600)
    assert 3 * x / 2 < F(1, 6)
    assert 11 * x / 4 + F(11, 6) * y < F(1, 6)
    assert 5 * (F(1, 4) + x / 3) < F(4, 3) * (1 - 2 * y)
    assert x + 21 * y < F(1, 12) and x + 40 * y < F(1, 9)
    assert F(314, 100 * 18) - F(315, 100 * 18) ** 3 / 6 > F(1, 6)
    for z, (positive, negative), arc in (
        (1, (3, -1), 2),
        (4, (-1, 3), 1),
    ):
        assert (positive - z) % 6 == (z - negative) % 6 == arc


def check_witnesses():
    source = Path(__file__).resolve().parents[3] / "复核记录/素数边/混合半圈清单.txt"
    count = 0
    for row in source.read_text().splitlines():
        h, a, b, _d = map(int, row.split(maxsplit=4)[:4])
        if (
            4 * max(abs(2 * b - h), abs(3 * a + b - h), abs(3 * (a + b) - 2 * h)) ** 2
            <= h
        ):
            count += 1
            assert h < 600
    print("in the original table through 600", count)


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Assertions required")
    constants()
    two = Board(2)
    coarse(two)
    tip(two)
    nearest()
    check_witnesses()
