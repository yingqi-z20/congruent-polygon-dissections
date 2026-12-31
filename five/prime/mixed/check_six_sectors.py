"""Finite part of 六段周期.md. Python 3.10+, no third-party packages."""

from fractions import Fraction as F

from check_near_half import Board, coarse, sample, test, tip


def sector(board, z):
    # X=a-h/6, Y=b-h/2, T=z*h/6+Z. Scale X,Y,Z by abs(Y).
    lines = {(-i, j) for i, j, m in board.keys if m and (i + z) % 3 == 0}
    roots = {F(j, i) for i, j, m in board.keys if not m and i % 3 == 0 and i}
    crossing = {F(d - b, a - c) for a, b in lines for c, d in lines if a > c}
    cuts = roots | crossing
    assert 0 in cuts
    seen = {}
    n = cnt = 0
    for y in (1, -1):
        # The cuts scale by y, including for y = -1.
        for x in sample({y * c for c in cuts}, True):
            for t in sample(a * x + b * y for a, b in lines):
                n += 1

                def trial(sign, x=x, y=y, t=t):
                    def permit(i, j, m):
                        k = sign * (i - 3 * j + z * m) % 6
                        if k % 3:
                            return k < 3
                        d = sign * (i * x - j * y + m * t)
                        assert not m or d
                        return (d >= 0) == (k == 0)

                    key = sum(1 << j for j, e in enumerate(board.keys) if permit(*e))
                    if key not in seen:
                        seen[key] = test(board, 2, permit, True)
                    return seen[key]

                if all(map(trial, (1, -1))):
                    cnt += 1
                    assert z == 1 and x < 0 and y > 0, (z, x, y, t)
    assert not board.limits
    print(
        "sector",
        z,
        "lines",
        len(lines),
        "cuts",
        len(cuts),
        "points",
        n,
        "masks tested",
        len(seen),
        "surviving points",
        cnt,
    )


def bounds():
    e = F(1, 100000)
    # Coarse windows, the two limiting rays of the forbidden axes,
    # and enough space in a sector on both sides of the transition.
    assert 6 * e < F(1, 6)
    assert 2 * (19 + 4 + 2) * e < F(1, 12)
    assert 100 * e < F(1, 6)
    # Projection onto a closest side normal. pi < 22/7.
    pi = F(22, 7)
    assert 2 * (1 - (pi * e / 3) ** 2 / 6) ** 2 > F(19, 10)
    assert 2 * pi * pi * F(5, 3) < 20 * F(19, 10)
    # ||pD||, ||2pY||, steps of 6p.
    assert 2 * 20 * 11**2 <= 5000
    assert 3 * 5000 * e**2 < F(1, 1000)
    # Middle, transition, uncovered cut for at most three arcs.
    assert 6 * 20 * 8**2 * e**2 + 5000 * e + 3 * 15000 * e**2 < F(1, 16)
    assert (6 * 20 * 40**2 + 24 * 15000) * e**2 < F(1, 16)
    assert 6 * (F(1, 16) + F(1, 1000)) < 1
    print("rational bounds verified, 3 |X| + |Y| <= h/100000 excluded")


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Assertions required")
    board = Board(2)
    coarse(board)
    tip(board)
    sector(board, 1)
    sector(board, 4)
    bounds()
