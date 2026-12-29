"""正十边形二十八等分的坐标和支撑线。在 Z[2cos(pi/10)] 中精确判号。"""
from itertools import combinations
from collections import defaultdict
from math import isqrt

if not __debug__:
    raise RuntimeError("复核须启用断言，请去掉 -O")

# V = exp(pi i/10)，g = V + 1/V。四元组是按 1,g,g²,g³ 排列的多项式。
# 八元组 (a,b) 表示 a+bV，坐标已乘 scale。权重另有公分母。
ZERO = (0,) * 8
Q = 10**24
G0 = 1902113032590307144232878


def quartic(z):
    return z**4 - 5*z*z*Q**2 + 5*Q**4


assert 19*Q < 10*G0 < 20*Q and quartic(G0) < 0 < quartic(G0+1)


def times_g(x):
    a, b, c, d = x
    return -5*d, a, b+5*d, c


def scaled(n, x):
    return tuple(n*t for t in x)


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))


def turn(k, z):
    """乘 V^k。V²=gV-1，V^10=-1。"""
    k %= 20
    a, b, c, d, u, v, w, t = z
    for _ in range(k % 10):
        a, b, c, d, u, v, w, t = -u, -v, -w, -t, a-5*t, b+u, c+v+5*t, d+w
    if k < 10:
        return a, b, c, d, u, v, w, t
    return -a, -b, -c, -d, -u, -v, -w, -t


def bar(z):
    a, b, c, d, u, v, w, t = z
    return a-5*t, b+u, c+v+5*t, d+w, -u, -v, -w, -t


def real2(z):
    a, b, c, d, u, v, w, t = z
    return 2*a-5*t, 2*b+u, 2*c+v+5*t, 2*d+w


def raw(x):
    a, b, c, d = x
    return ((d*G0+c*Q)*G0+b*Q*Q)*G0+a*Q**3


def sign(x):
    a, b, c, d = x
    if not (a or b or c or d):
        return 0
    t = raw(x)
    # 在 [1.9,2] 上用导数上界检验，区间不足时拒绝。
    assert abs(t) > (abs(b)+4*abs(c)+12*abs(d))*Q**2
    return 1 if t > 0 else -1


def det_sign(d, z):
    """方向 d*pi/20 与 z 的有向叉积的符号。"""
    if d % 2:
        j = d // 2
        return sign(add(turn(-j-1, z), turn(-j, z))[4:])
    return sign(turn(-d//2, z)[4:])


def convex(points, directions):
    n = len(points)
    assert n >= 3 and len(directions) == n
    for k, (p, d) in enumerate(zip(points, directions)):
        assert 0 <= d < 40
        q = points[(k+1) % n]
        delta = sub(q, p)
        assert det_sign(d, delta) == 0 and det_sign(d-10, delta) == 1
        assert (directions[(k+1) % n] - d) % 40 in range(1, 20)
    # 方向严格递增且恰转一周，闭合折线是严格凸的逆时针边界。
    assert sum((d-directions[k-1]) % 40 for k, d in enumerate(directions)) == 40


def record(table, d, p, value):
    """按无向平行类和端点记录。有向边起点加，终点减。"""
    if not value:
        return
    key = d % 20, p
    new = table.get(key, 0) + value
    if new:
        table[key] = new
    elif key in table:
        del table[key]


def meet(i, h, j, k):
    """2 Re(V^-i z)=h 与 2 Re(V^-j z)=k 的交点。"""
    a = 2*(i-j)
    y = sub(turn(i, h+(0,)*4), turn(2*i-j, k+(0,)*4))
    # (1 - V^a)z=y。V^a 的 20 次方是 1。
    t, z = y, ZERO
    for n in range(19, 0, -1):
        z = add(z, scaled(n, t))
        t = turn(a, t)
    assert all(c % 20 == 0 for c in z)
    p = tuple(c // 20 for c in z)
    assert real2(turn(-i, p)) == h and real2(turn(-j, p)) == k
    return p


def supports(halfplanes):
    """相交的半平面方向去重，平行时取紧约束。"""
    result = {}
    for i, h in halfplanes:
        if i not in result or sign(sub(h, result[i])) < 0:
            result[i] = h
    return result


def boundary(table, halfplanes, value):
    """给定有界凸域的全部法向约束，把其边界加入 table。"""
    H = supports(halfplanes)
    vertices = defaultdict(set)
    for i, j in combinations(H, 2):
        if (i-j) % 10 == 0:
            continue
        p = meet(i, H[i], j, H[j])
        if all(sign(sub(h, real2(turn(-k, p)))) >= 0 for k, h in H.items()):
            vertices[i].add(p)
            vertices[j].add(p)
    for i, pts in vertices.items():
        if len(pts) < 2:
            continue
        assert len(pts) == 2
        p, q = pts
        if sign(turn(-i, sub(q, p))[4:]) < 0:
            p, q = q, p
        assert sign(turn(-i, sub(q, p))[4:]) > 0
        record(table, 2*i+10, p, value)
        record(table, 2*i+10, q, -value)


def floor_value(x, divisor):
    """下取整，复查相邻两条不等式。"""
    n = raw(x)//(Q**3*divisor)
    a, b, c, d = x
    r = a-n*divisor, b, c, d
    if sign(r) < 0:
        n -= 1
    assert sign((a-n*divisor, b, c, d)) >= 0
    assert sign((a-(n+1)*divisor, b, c, d)) < 0
    return n


ONE = (1, 0, 0, 0)
G = times_g(ONE)
M = 10**6


def product(a, b):
    z = (0, 0, 0, 0)
    for k in reversed(a):
        z = add(times_g(z), scaled(k, b))
    return z


def square(a):
    return product(a, a)


def modulus_squared(p):
    a, b = p[:4], p[4:]
    return add(add(square(a), square(b)), times_g(product(a, b)))


def floor_modulus(p, scale):
    return isqrt(floor_value(scaled(M*M, modulus_squared(p)), scale*scale))


def approx(p, scale):
    # 实部向下取整，虚部向零取整。单位为百万分之一。
    x = floor_value(scaled(M, real2(p)), 2*scale)
    y = sign(p[4:])*floor_modulus(sub(p, bar(p)), 2*scale)
    return x, y
