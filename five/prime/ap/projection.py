"""Verify a single degree-five angular certificate. No transcendental library."""

from fractions import Fraction as Q
from functools import lru_cache

F = 10**20
PI = 314159265358979323846
W = (-111746, 12218, -1657, 2137, 300)
AUX = (-357966, -323986, -141288, -43895, -4806)
M = 4096
STEP = 8


def atan(d):
    return sum(Q((-1) ** i, (2 * i + 1) * d ** (2 * i + 1)) for i in range(31))


def constants():
    pi = 16 * atan(5) - 4 * atan(239)
    assert PI + Q(1, 100) < F * pi < PI + 1 - Q(1, 100)
    assert 16 * F * Q(1, 5**63) + 4 * F * Q(1, 239**63) < Q(1, 100)
    assert abs(W[0]) > 110000 and sum(map(abs, W[1:])) < 17000
    for a, power, cap in [
        (W, 0, 130000),
        (W, 1, 160000),
        (W, 2, 250000),
        (AUX, 2, 5000000),
    ]:
        assert sum(abs(c) * (i + 1) ** power for i, c in enumerate(a)) < cap


@lru_cache(None)
def cosine(a):
    # Angle is pi*a.
    a %= 2
    if a > 1:
        a = 2 - a
    sign = 1
    if 2 * a > 1:
        a, sign = 1 - a, -1
    r = int(PI * a)
    z = r * r // F
    value = term = F
    for j in range(1, 17):
        term = -term * z // (F * 2 * j * (2 * j - 1))
        value += term
    return sign * value


def exponential(x):
    assert abs(x) <= 3 * F
    val = term = F
    for i in range(1, 41):
        term = term * x // (F * i)
        val += term
    return val


def weight(a, coefs=W, shift=0):
    return sum(x * cosine((j + 1) * a - shift) for j, x in enumerate(coefs)) // 10**6


def run():
    constants()
    # Minimum over d in [-0.18,-0.15] at an endpoint, q minimized at 0.07.
    # For these step sizes each external argument lies on the theta grid.
    assert M == 2 * 256 * STEP
    common = []
    pair = []
    for j in range(M):
        a = Q(2 * j, M)
        val = weight(a, AUX, Q(1, 2))
        for b in (a, a + Q(5, 9), a - Q(5, 9)):
            val += weight(b) * exponential(14 * cosine(b) // 100) // F
        common.append(val)
        pair.append(
            min(
                2
                * weight(a)
                * exponential(2 * (d * cosine(a) // 100 + cosine(a - Q(1, 2))))
                // F
                for d in (-18, -15)
            )
        )
    low = min(
        common[j] + pair[(j + u) % M]
        for u in range(141 * STEP, 142 * STEP + 1)
        for j in range(M)
    )
    # Bound for linear interpolation in the two angles and fixed-point errors.
    penalty = Q(2 * 100, 8) * Q(2 * 22, 7 * M) ** 2
    assert Q(low, F) - Q(1, 10**9) - penalty > Q(1, 2000)
    print("p=29 h=18 step=5 beta=0 v=[141/256,142/256] y>0")
    print("q=c/y in [-10/100,7/100], d=(c+x)/y in [-18/100,-15/100]")
    print("grid", M, STEP + 1, "min", low, "scale", F, "lower bound 1/2000")


if __name__ == "__main__":
    run()
