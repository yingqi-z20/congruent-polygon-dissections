"""Rational cell checks for 单角大平移再续.md, with angles in turns."""

from fractions import Fraction as Q
from itertools import product

from check_large import Board, scanX, scanY


def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def near_zero():
    # The boundaries t = sign*b + 1/2 ± (2*b - 3/4) are in scanY.
    left, right = Q(3, 8), Q(2, 5)
    for sign in (1, -1):
        for b, t in scanY(left, right, sign, 3):
            check(abs((t - sign * b) % 1 - Q(1, 2)) < 2 * b - Q(3, 4), b, t)
        # In scanX, t=2*Omega. Boundaries t = 2*sign*b ± (1/2-b)
        # and t = 2*sign*b are present for radius 5.
        for b, t, *_ in scanX(left, right, sign, 5, 0):
            if b == left:
                continue
            d = abs((t - 2 * sign * b + Q(1, 2)) % 1 - Q(1, 2))
            check(0 < d <= Q(1, 2) - b, b, t, sign)


def special():
    # 1/10 < l < 3/28.  Test only strict exclusions on this open interval.
    # The two arguments of ang are the endpoints of an affine function.
    def forbidden(a, b):
        return any(
            n + Q(1, 4) <= min(a, b) <= max(a, b) <= n + Q(3, 4)
            and (a != b or n + Q(1, 4) < a < n + Q(3, 4))
            for n in range(-10, 11)
        )

    board = Board(7)
    for sign, sp in product((1, -1), repeat=2):
        a = 0
        for n, (i, j, k) in enumerate(board.keys):
            # L at i*A-j*B. The row with coefficient +5 of the short b
            # moves by pi-5*l = -w, strictly between -2*phi and zero.
            if any((v == 0 and u < 0) or -sign * v == 5 for u, v, _ in board.inc[n]):
                continue

            def ang(l, sp=sp, j=j, k=k, sign=sign):
                b = Q(1, 2) - l
                w = 5 * l - Q(1, 2)
                phi = Q(3, 4) * w
                rho = sp * (Q(3, 4) - 7 * l)
                return phi - (j + 1 - 2 * k) * sign * b + (2 * k - 1) * rho

            if not forbidden(ang(Q(1, 10)), ang(Q(3, 28))):
                a |= 1 << n
        check(not board.sat(a, False), sign, sp)
        check(board.limits == 0)
        print("special w=5l-pi", sign, sp, "allowed", a.bit_count(), "excluded")


if __name__ == "__main__":
    near_zero()
    special()
    print("OK")
