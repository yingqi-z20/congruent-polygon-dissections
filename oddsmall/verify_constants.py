"""用有理数逐项核对文本中用到的三角函数和欧拉函数界。"""
from fractions import Fraction as Q
from math import factorial, prod


def atan_bounds(t):
    # 在 (0,1) 内取反正切的交错级数。
    assert 0 < t < 1
    lo = sum((-1)**k * t**(2*k+1) / (2*k+1) for k in range(24))
    return lo, lo+t**49/49


def check_pi():
    # Machin 公式。tan(4 arctan(1/5)) = 120/119，减去 arctan(1/239) 即 pi/4。
    a, b = atan_bounds(Q(1, 5))
    c, d = atan_bounds(Q(1, 239))
    l, u = 16*a-4*d, 16*b-4*c
    assert Q('3.141592653589793') < l < u < Q('3.141592653589794')
    assert Q('3.14159') < l < u < Q('3.14160')
    assert 120*239-119 == 119*239+120


def alternating(t, shift, degree):
    assert 0 <= t < 2 and shift in (0, 1) and degree >= 4
    terms = [(-1)**k * t**(2*k+shift) / factorial(2*k+shift)
             for k in range(1+(degree-shift)//2)]
    return sorted([sum(terms[:-1]), sum(terms)])


def trig(fraction, shift, degree=12):
    assert isinstance(fraction, Q) and 0 <= fraction < Q(1, 2)
    x = Q('3.14159')*fraction
    y = Q('3.14160')*fraction
    assert y < Q('3.14159')/2
    if shift == 0:
        x, y = y, x
    return alternating(x, shift, degree)[0], alternating(y, shift, degree)[1]


def check_bounds():
    # 定理 24、29 中的三角界。
    H, H1 = trig(Q(1, 7), 0, 8)
    _, F = trig(Q(1, 7), 1, 8)
    C, C1 = trig(Q(2, 7), 0, 8)
    S, S1 = trig(Q(2, 7), 1, 8)
    assert H > Q('.9') and F < Q('.44')
    assert trig(Q(1, 168), 1, 8)[1] < trig(Q(1, 168), 0, 8)[0]*Q('.02')
    assert Q('.9') - Q('.44')*Q(102, 98) > Q(2, 5)
    assert Q('.62') < C < C1 < Q('.63') and S > Q('.78')
    assert trig(Q(1, 6), 0, 8)[0] > Q('.86')
    assert H1 < Q(2, 5)*Q('.62') + Q('.78')*Q('.86')
    assert trig(Q(3, 14), 1, 10)[1] < trig(Q(3, 14), 0, 10)[0]*Q('.81')
    assert Q('.81') < Q(56, 63)
    # 定理 26、27。
    H, H1 = trig(Q(1, 7), 0)
    _, F = trig(Q(1, 7), 1)
    C, C1 = trig(Q(2, 7), 0)
    S, S1 = trig(Q(2, 7), 1)
    assert C+Q(2, 5) > S1
    assert trig(Q(3, 7), 0)[1] < Q('.28')

    def zmin(l):
        t = Q(2, 7)-l
        return H-F*trig(t, 0)[1]/trig(t, 1)[0]

    assert zmin(Q(7, 20)/7) > Q(2, 5)
    for g, l, z, projection in [
        (Q(3, 8), Q(5, 56), Q('.28'), Q('.919')),
        (Q(7, 16), Q(1, 16), Q('.38'), Q('.931')),
        (Q(1, 2), Q(1, 32), Q('.475'), Q('.907')),
    ]:
        assert zmin(l) > z
        assert z+S*trig(Q(3, 16), 0)[0] > H1
        angle = max(Q(2, 7)-Q(3, 16), g-Q(2, 7))
        assert z*C+S*trig(angle, 0)[0] > projection > H1
    for i in (2, 4):
        assert trig(Q(i, 9), 1)[0] > Q(8, 13)


def check_totient():
    primes = [p for p in range(3, 60) if all(p % k for k in range(2, p))]
    assert len(primes) == 16
    assert prod(Q(p-1, p) for p in primes) == Q(25684239974400, 95993978542907) > Q(4, 15)
    assert (7-1)**10 > 7**9 and (48*8)**10 > 3**10 * 210**9
    assert 2940**9 > (4*330)**10 and (330-2)*(330-26) > 28*2940


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请启用 Python 断言")
    check_pi()
    check_bounds()
    check_totient()
    print('constants verified')
