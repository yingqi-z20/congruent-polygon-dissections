"""Exact checks for 单角五分之二周端点.md. Python standard library only."""

from fractions import Fraction as Q

from check_far import check, expo
from check_large import Board, samples


def joint(sign):
    radius = 5
    board = Board(radius)
    zero = []
    for n, (i, j, k) in enumerate(board.keys):
        # W columns have labels i*A-j*B. At X the effective angle is
        # i*A+(2*k-j)*B plus 2*k*arg(tau/(u*R_B)).
        h = 2 * k - j
        if h % 5 == 0:
            zero.append((n, i, h // 5, k))

    xcuts = {Q(-i, t) for _, i, t, k in zero if not k and t}
    lines = [(i, t) for _, i, t, k in zero if k]
    xcuts |= {Q(j - i, t - u) for i, t in lines for j, u in lines if t < u}
    positive, negative = [
        sum(
            1 << idx
            for idx, (i, j, k) in enumerate(board.keys)
            if (d * 2 * (2 * k - j)) % 5 in (1, 2)
        )
        for d in (1, -1)
    ]
    count = 0
    for x in samples(xcuts, Q(-100), Q(100)):
        if any(not k and (i + 5 * t) % 6 and i + t * x == 0 for _, i, t, k in zero):
            continue
        for y in samples([-i - t * x for i, t in lines], Q(-2000), Q(2000)):
            count += 1
            pa, ma = positive, negative
            for idx, i, t, k in zero:
                d = sign * (i + t * x + k * y)
                if d > 0 or (d == 0 and not k):
                    pa |= 1 << idx
                if d < 0 or (d == 0 and not k):
                    ma |= 1 << idx
            check(not (board.sat(pa, True) and board.sat(ma, True)), sign, x, y)
    check(board.limits == 0)
    print("sign", sign, "shared angle tests", count, "budget hits", board.limits)


weights = [
    (0, 186, 36, 1, (-2190, 4104, -2810, 890, 0)),
    (186, 292, 18, 6, (-65, -1985, 2054, -2950, 2943)),
    (292, 382, 36, 2, (2484, -4275, 2484, 0, -725)),
]


def transform():
    last = 0
    for lo, hi, phase, t, w in weights:
        check(lo == last < hi and sum(w) < 0)
        last = hi
        bounds = []
        for j in range(5):
            v = Q(0)
            for i, c in enumerate(w):
                h = (i - j) % 5 in (0, 1, 4)
                deg = phase + 144 * (i if h else j)
                # cos(deg) = sin(90+deg); expo uses radians 2*pi*i/n.
                args = (Q(lo, 1000), Q(hi, 1000)) if h else (Q(-1),)
                part, arg = divmod(90 + deg, 180)
                vals = [expo(360, arg, (-1) ** part * x * t) for x in args]
                v += min(c * a for pair in vals for a in pair)
            bounds.append(v)
        check(min(bounds) > Q(1, 10))
        print(
            "x/1000",
            lo,
            hi,
            "sum",
            sum(w),
            "floors of 1000 * column lower bounds",
            *(int(v * 1000) for v in bounds),
        )
    check(last == 382 and (3 - 2 * Q(last, 1000)) ** 2 < 5)


if __name__ == "__main__":
    joint(1)
    joint(-1)
    transform()
    print("OK")
