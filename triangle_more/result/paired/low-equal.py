"""同一角比，低半径情形的有理数区间。用 Python 3.10 以上，保留断言。"""

from fractions import Fraction as F
from math import factorial

scale = 10**9
K = 500
R = F(5011, 10000)
root3_lower = F(173205, 100000)
assert root3_lower**2 < 3


def upper_sin(d):
    # 0 到 60 度，利用正弦单调递增和交错级数。
    t = F(d, 180) * F(314159265360, 10**11)
    u = sum((-1) ** j * t ** (2 * j + 1) / factorial(2 * j + 1) for j in range(11))
    return F(1 + int(scale * u), scale)


def lower_cos(d):
    # 0 到 6 度。
    t = F(d, 180) * F(314159265360, 10**11)
    l = sum((-1) ** j * t ** (2 * j) / factorial(2 * j) for j in range(10))
    return F(int(scale * l), scale)


def verify(h0, h1):
    u, v = 30 + h0, 30 + h1
    smax, cmax = upper_sin(v), upper_sin(90 - u)
    lam = 60 - 2 * h1
    t = F(lam, 180) * F(314159265358, 10**11)
    cl = lower_cos(lam)
    sb = upper_sin(lam)
    t2 = F(lam, 180) * F(314159265360, 10**11)
    sl = t - t2**3 / 6
    assert 0 <= cl <= 1 and 0 <= sl <= sb
    worst = 10
    for i in range(K):
        l = F(i, K)
        r = F(i + 1, K)
        T = min(1 / (3 + l**4), 4 * R**2 / (1 / smax**2 + l**4 / cmax**2))
        A = 1 - (1 - r * r) * cl / 2 - l * sl
        B = max(0, l * cl - (1 - l * l) * sb / 2 - r * r / root3_lower)
        C = A * A + B * B
        assert A > 0 and A * A * T < 1 and C * C * T < A * A
        gap = (2 + 3 * C * T) ** 2 - 36 * A * A * T
        assert gap > 0
        worst = min(worst, gap)
    print(h0, h1, K, int(worst * 10**6))


# 五个区间的端点依次为 0,27,28,29,29.5,30 度。
bounds = (0, 27, 28, 29, F(59, 2), 30)
assert R * 2 * lower_cos(F(15, 4)) > 1
for x, y in zip(bounds, bounds[1:]):
    verify(x, y)
