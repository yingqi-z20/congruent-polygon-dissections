"""用 Machin 恒等式与交错级数给出 sin(jπ/n) 的有理包围。"""
from fractions import Fraction as F
from math import factorial

if not __debug__:
    raise RuntimeError("复核须打开断言")


def atan_bounds(q):
    # 前 28 项给出下界。再加正项得到上界。
    a = sum(F((-1) ** i, (2*i+1)*q**(2*i+1)) for i in range(28))
    return a, a + F(1, 57*q**57)


def constants(n=30):
    assert n in (20, 30)
    l, u = atan_bounds(5)
    a, b = atan_bounds(239)
    low, high = 16*l-4*b, 16*u-4*a
    assert 3 < low < high < F(22, 7)
    # 只对 1..n/2-1 求值。正弦递增且 Taylor 项绝对值严格递减。
    scale = 10**23
    out = [0]
    for j in range(1, n//2):
        x, y = low*j/n, high*j/n
        assert y < low/2
        lo = sum((-1)**i*x**(2*i+1)/factorial(2*i+1) for i in range(16))
        hi = sum((-1)**i*y**(2*i+1)/factorial(2*i+1) for i in range(17))
        m = int(lo*scale + F(1, 2))
        assert m - 1 <= lo*scale < hi*scale <= m + 1
        out.append(m)
    return out + [scale]


if __name__ == "__main__":
    import sys
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    print(f"// sin(j*pi/{n}) * 10^23, absolute error at most 1")
    print("constexpr Wide first_quadrant[] = {")
    for value in constants(n):
        print(f"    Wide({value//10**6}LL)*1000000 + {value%10**6},")
    print("};")
