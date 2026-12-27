"""正十五边形 40 等分中的严格实流。只用 Python 标准库和整数运算。"""

from bisect import bisect_left, bisect_right
from collections import defaultdict
from functools import cache
from pathlib import Path


if not __debug__:
    raise RuntimeError("请去掉 -O，复核需要启用 assert")


# A=exp(2*pi*i/3)，B=exp(2*pi*i/5)，U=exp(2*pi*i/15)=A²B²。
# 以 1,B,B²,B³,A,AB,AB²,AB³ 为整数基。
ZERO = (0,) * 8
ONE = (1, 0, 0, 0, 0, 0, 0, 0)
N = 15
SCALE = 60


def mul(c, x):
    return tuple(c * a for a in x)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def rot(k, x):
    """乘 U^k，分别用 1+A+A²=0 及 1+B+B²+B³+B⁴=0 约化。"""
    p, q = 2*k % 3, 2*k % 5
    r = x[:4] + (0,)
    s = x[4:] + (0,)
    a, b, c, d, u = r[-q:] + r[:-q]
    e, f, g, h, v = s[-q:] + s[:-q]
    a, b, c, d = a-u, b-u, c-u, d-u
    e, f, g, h = e-v, f-v, g-v, h-v
    if p == 0:
        return a, b, c, d, e, f, g, h
    if p == 1:
        return -e, -f, -g, -h, a-e, b-f, c-g, d-h
    return e-a, f-b, g-c, h-d, -a, -b, -c, -d


def bar(x):
    a, b, c, d, e, f, g, h = x
    return (a-b-e+f, f-b, d-b-h+f, c-b-g+f, f-e, f, f-h, f-g)


def root(k):
    return rot(k, ONE)


# u=U+U^-1=2*cos(24°)，在 1.8 到 2 之间，且是下面四次式在该区间内唯一的根。
def quartic(p, q):
    return p**4 - p**3*q - 4*p**2*q**2 + 4*p*q**3 + q**4


Q = 10**14
L = 182709091528520
assert 9*Q < 5*L < 10*Q and quartic(L, Q) < 0 < quartic(L + 1, Q)


def real_coeffs(x):
    """返回 2 Re(x) 关于 1,u,u²,u³ 的系数。"""
    a, b, c, d, e, f, g, h = x
    r = b-c-d-f
    return (2*a-c-d-e+2*f+g, -3*r-4*g+h, -f, r+g)


def sign(x):
    """Re(x) 的严格符号。u 的次数为 4。"""
    a, b, c, d = real_coeffs(x)
    if not (a or b or c or d):
        return 0
    p, q = L, Q
    while True:
        t = a*q**3 + b*p*q**2 + c*p**2*q + d*p**3
        err = (abs(b) + 4*abs(c) + 12*abs(d))*q**2
        if abs(t) > err:
            return 1 if t > 0 else -1
        p, q = 2*p, 2*q
        if quartic(p + 1, q) < 0:
            p += 1


def raw(x):
    """排序用整数近似。另以 sign 逐对检查顺序。"""
    a, b, c, d = real_coeffs(x)
    return a*Q**3 + b*L*Q**2 + c*L**2*Q + d*L**3


# 点和网格截距均储为 SCALE 倍。c=cos(pi/15)，v=1/(U^-1-U)。
C = mul(-SCALE // 2, add(root(7), root(-7)))
V = ZERO
for j in range(14):
    V = add(V, mul((SCALE//15)*(14-j), root(2*j+1)))
assert sub(rot(-1, V), rot(1, V)) == mul(SCALE, ONE)
assert bar(V) == mul(-1, V)
assert bar(C) == C
DIRECTIONS = tuple(rot(k, mul(s, V)) for s in (1, -1) for k in range(N))


def real_part(x):
    r = add(x, bar(x))
    assert all(a % 2 == 0 for a in r)
    return tuple(a // 2 for a in r)


def grid():
    # 每一轮偏移，包括零偏移，恰有十五种不同值。
    shifts = {real_part(z) for z in DIRECTIONS}
    assert len(shifts) == N and ZERO in shifts
    two = mul(2*SCALE, ONE)
    s = {C, mul(-1, C), mul(2, C)}
    for _ in range(2):
        s = {x for h in s for d in shifts for x in [add(h, d)]
             if sign(add(two, x)) >= 0 and sign(sub(two, x)) >= 0}
    s = sorted(s, key=raw)
    assert all(sign(sub(b, a)) > 0 for a, b in zip(s, s[1:]))
    return s


# 直线记作 (j,eps,B)，方程 P+eps U^{2j} bar(P)=B。
# eps=+1 的直线垂直 U^j，eps=-1 的平行 U^j。
def grid_line(j, h):
    return (j, 1, mul(-2, rot(j, h)))


@cache
def meet(l1, l2):
    j, s, b = l1
    k, t, c = l2
    # (1-a)P=b-ac，a=s t U^{2(j-k)}。
    def times_a(x):
        return mul(s * t, rot(2 * (j - k), x))
    assert times_a(ONE) != ONE
    # a^30=1，(1-a)(29+28a+...+a^28)=30。
    r, acc = sub(b, times_a(c)), ZERO
    for m in range(29, 0, -1):
        acc = add(acc, mul(m, r))
        r = times_a(r)
    assert all(v % 30 == 0 for v in acc)
    p = tuple(v // 30 for v in acc)
    assert sub(p, times_a(p)) == sub(b, times_a(c))
    return p


def cut(poly, j, h):
    line = grid_line(j, h)
    # 顶点附着的是从前一顶点指向它的那条直线。
    left, right = [], []
    prev = sign(add(rot(-j, poly[-1][0]), h))
    for p, edge in poly:
        cur = sign(add(rot(-j, p), h))
        if prev * cur < 0:
            q = meet(edge, line)
            left.append((q, edge if prev > 0 else line))
            right.append((q, edge if prev < 0 else line))
        if cur >= 0:
            left.append((p, line if cur == 0 and prev < 0 else edge))
        if cur <= 0:
            right.append((p, line if cur == 0 and prev > 0 else edge))
        prev = cur
    assert len(left) >= 3 and len(right) >= 3
    return left, right


def chambers():
    sector = [(ZERO, (8, -1, ZERO)),
              (mul(SCALE, ONE), (0, -1, ZERO)),
              (mul(SCALE//2, add(ONE, root(1))), grid_line(8, C))]
    heights = grid()
    keys = list(map(raw, heights))
    polys = [sector]
    for j in (0, *range(N-1, 0, -1)):
        # 将每个投影 p 与有序截距表归并。用严格符号复核每个插入位置。
        @cache
        def locate(p):
            x = mul(-1, rot(-j, p))
            lo = bisect_left(keys, raw(x))
            hi = bisect_right(keys, raw(x))
            assert lo == 0 or sign(sub(x, heights[lo - 1])) > 0
            assert hi == len(heights) or sign(sub(heights[hi], x)) > 0
            assert lo == hi or sign(sub(x, heights[lo])) == 0
            return lo, hi
        nxt = []
        for poly in polys:
            ranges = [locate(p) for p, _ in poly]
            lower = min(hi for lo, hi in ranges)
            upper = max(lo for lo, hi in ranges)
            for h in heights[lower:upper]:
                first, poly = cut(poly, j, h)
                nxt.append(first)
            nxt.append(poly)
        locate.cache_clear()
        polys = nxt
    return polys


def check_cell(poly):
    # 同时检查各顶点及每条边法向、来向，所有边均沿逆时针。
    for i, (p, (j, e, b)) in enumerate(poly):
        prev = poly[i - 1][0]
        for x in (prev, p):
            assert add(x, mul(e, rot(2 * j, bar(x)))) == b
        d = sub(p, prev)
        other = sub(poly[(i + 1) % len(poly)][0], p)
        # Im(bar(d)*other)>0，用 U^-1-U 给出实部符号。
        # 先将 d 转到实轴或虚轴，再比较两个分量。
        d = rot(-j, d)
        other = rot(-j, other)
        if e == -1:
            assert sign(d) * sign(sub(rot(-1, other), rot(1, other))) > 0
        else:
            assert -sign(other) * sign(sub(rot(-1, d), rot(1, d))) > 0


def verify():
    polys = chambers()
    assert len(polys) == 12933
    weights = (Path(__file__).parent / "weights.txt").read_text().splitlines()
    assert len(weights) == len(polys)
    unit = 49152
    count = 0
    endpoints = defaultdict(int)

    def record(k, p, v):
        endpoints[k, p] += v
        endpoints[k, bar(p)] -= v

    for index, (poly, row) in enumerate(zip(polys, weights)):
        check_cell(poly)
        coeff = list(map(int, row.split()))
        assert len(coeff) == 30 and all(x == 0 or 1045 <= x <= 20377 for x in coeff)
        assert all(sum(coeff[i::3]) == unit for i in range(3))
        # 在胞腔内部，30 条边的合法性均由建网截距决定。
        # 取顶点均值作检验，直接用乘过顶点数的坐标。
        m = len(poly)
        center = tuple(map(sum, zip(*(p for p, line in poly))))
        outer, inner = mul(2 * m, C), mul(m, C)
        for h, (d, weight) in enumerate(zip(DIRECTIONS, coeff)):
            x = add(center, mul(m, d))
            projections = [rot(k, x) for k in range(N)]
            legal = (all(sign(add(u, outer)) > 0 for u in projections)
                     and any(sign(sub(u, inner)) > 0 for u in projections))
            assert bool(weight) == legal, (index, h)
            if not weight:
                continue
            count += 1
            for i, (p, (j, e, b)) in enumerate(poly):
                start = poly[i - 1][0]
                record(e, rot(-j, add(start, d)), weight)
                record(e, rot(-j, add(p, d)), -weight)
    assert count == 248724
    result = {k: w for k, w in endpoints.items() if w}
    expected = {(1, mul(2*SCALE, root(7))): unit,
                (1, mul(2*SCALE, root(8))): -unit,
                (1, mul(-SCALE, root(7))): -unit,
                (1, mul(-SCALE, root(8))): unit}
    assert result == expected, (len(result), list(result.items())[:10])
    print("严格实流已核验", len(polys), "个源胞腔", count, "个正系数")
    print("剩余端点", result)


if __name__ == "__main__":
    verify()
