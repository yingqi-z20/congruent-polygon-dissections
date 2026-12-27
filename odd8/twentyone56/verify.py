"""正二十一边形 56 等分中的严格实流。只用 Python 标准库和整数运算。"""

from bisect import bisect_left, bisect_right
from collections import defaultdict
from functools import cache
from pathlib import Path
import sys


if not __debug__:
    raise RuntimeError("请去掉 -O，复核需要启用 assert")


# A=exp(2*pi*i/3)，B=exp(2*pi*i/7)，U=exp(2*pi*i/21)=A B^(-2)。
# 以 1,B,...,B^5,A,AB,...,AB^5 为整数基。
ZERO = (0,) * 12
ONE = (1,) + (0,) * 11
N = 21
SCALE = 84


def mul(c, x):
    return tuple(c * a for a in x)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def rot(k, x):
    """乘 U^k，分别用 1+A+A²=0 及 1+B+...+B^6=0 约化。"""
    p, q = k % 3, -2*k % 7
    r = x[:6] + (0,)
    s = x[6:] + (0,)
    a, b, c, d, e, f, u = r[-q:] + r[:-q]
    g, h, i, j, l, m, v = s[-q:] + s[:-q]
    a, b, c, d, e, f = a-u, b-u, c-u, d-u, e-u, f-u
    g, h, i, j, l, m = g-v, h-v, i-v, j-v, l-v, m-v
    if p == 0:
        return a, b, c, d, e, f, g, h, i, j, l, m
    if p == 1:
        return -g, -h, -i, -j, -l, -m, a-g, b-h, c-i, d-j, e-l, f-m
    return g-a, h-b, i-c, j-d, l-e, m-f, -a, -b, -c, -d, -e, -f


def bar(x):
    a, b, c, d, e, f, g, h, i, j, k, l = x
    return (a-b-g+h, h-b, f-b-l+h, e-b-k+h, d-b-j+h, c-b-i+h,
            h-g, h, h-l, h-k, h-j, h-i)


def root(k):
    return rot(k, ONE)


def sextic(p, q):
    return (p**6 - p**5*q - 6*p**4*q**2 + 6*p**3*q**3
            + 8*p**2*q**4 - 8*p*q**5 + q**6)


# u=U+U^-1。u 的最小多项式在 (1.9,2) 上严格递增。
Q = 10**15
L = 1911145611572281
assert 19*Q < 10*L < 20*Q and sextic(L, Q) < 0 < sextic(L + 1, Q)


def real_coeffs(x):
    """返回 2 Re(x) 关于 1,u,...,u^5 的系数。"""
    a, b, c, d, e, f, g, h, i, j, k, l = x
    r, s = c+f, d+e
    return (2*a-3*r+2*s-g-2*h+3*i-2*k, -3*b+8*r-5*s+3*h-9*i+5*j+l,
            r-s+4*h-i+k, b-6*r+5*s-h+6*i-5*j, -h, r-s-i+j)


def sign(x):
    """Re(x) 的严格符号。u 的次数为 6。"""
    a, b, c, d, e, f = real_coeffs(x)
    if not (a or b or c or d or e or f):
        return 0
    p, q = L, Q
    while True:
        t = (a*q**5 + b*p*q**4 + c*p**2*q**3
             + d*p**3*q**2 + e*p**4*q + f*p**5)
        err = (abs(b) + 4*abs(c) + 12*abs(d) + 32*abs(e) + 80*abs(f))*q**4
        if abs(t) > err:
            return 1 if t > 0 else -1
        p, q = 2*p, 2*q
        if sextic(p + 1, q) < 0:
            p += 1


def raw(x):
    """供排序的整数近似。另以 sign 逐对核对顺序。"""
    a, b, c, d, e, f = real_coeffs(x)
    return (a*Q**5 + b*L*Q**4 + c*L**2*Q**3
            + d*L**3*Q**2 + e*L**4*Q + f*L**5)


# 点和网格截距均储为 SCALE 倍。c=cos(pi/21)，v=1/(U^-1-U)。
C = mul(-SCALE // 2, add(root(10), root(-10)))
V = ZERO
for j in range(20):
    V = add(V, mul((SCALE//21)*(20-j), root(2*j+1)))
assert sub(rot(-1, V), rot(1, V)) == mul(SCALE, ONE)
assert bar(V) == mul(-1, V)
assert bar(C) == C
DIRECTIONS = tuple(rot(k, mul(s, V)) for s in (1, -1) for k in range(N))


def real_part(x):
    r = add(x, bar(x))
    assert all(a % 2 == 0 for a in r)
    return tuple(a // 2 for a in r)


def grid():
    shifts = {real_part(z) for z in DIRECTIONS}
    assert len(shifts) == N and ZERO in shifts
    unit = mul(SCALE, ONE)
    s = {add(h, d) for h in [C, mul(-1, C), mul(2, C)] for d in shifts}
    s.update(add(C, add(a, b)) for a in shifts for b in shifts)
    s = sorted((x for x in s if sign(add(unit, x)) >= 0
                and sign(sub(unit, x)) >= 0), key=raw)
    assert len(s) == 82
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
    # a^42=1，(1-a)(41+40a+...+a^40)=42。
    r, acc = sub(b, times_a(c)), ZERO
    for m in range(41, 0, -1):
        acc = add(acc, mul(m, r))
        r = times_a(r)
    assert all(v % 42 == 0 for v in acc)
    p = tuple(v // 42 for v in acc)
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
    sector = [(ZERO, (11, -1, ZERO)),
              (mul(SCALE, ONE), (0, -1, ZERO)),
              (mul(SCALE//2, add(ONE, root(1))), grid_line(11, C))]
    heights = grid()
    keys = list(map(raw, heights))
    # 若 z=Re(-U^-j x) 落在第 b 个投影区间内，则恰有 b 个截距小于 z。
    # 测试 z<h 等价于 b<=rank(h)，区间外截距用两个哨兵。
    index = {h: i for i, h in enumerate(heights)}

    def rank(h):
        if h in index:
            return index[h]
        if sign(sub(h, mul(SCALE, ONE))) > 0:
            return len(heights)
        assert sign(add(h, mul(SCALE, ONE))) < 0
        return -1

    polys = [(sector, (1 << (2*N)) - 1, 0)]
    for j in (0, *range(N-1, 0, -1)):
        d = [real_part(rot(-j, v)) for v in DIRECTIONS]
        outer = [rank(add(mul(2, C), t)) for t in d]
        inner = [rank(sub(t, C)) for t in d]

        def masks(ranks):
            return [sum(1 << i for i, r in enumerate(ranks) if b <= r)
                    for b in range(len(heights) + 1)]

        mask_out, mask_in = masks(outer), masks(inner)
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
        for poly, out, hole in polys:
            ranges = [locate(p) for p, _ in poly]
            lower = min(hi for lo, hi in ranges)
            upper = max(lo for lo, hi in ranges)
            for b in range(lower, upper):
                first, poly = cut(poly, j, heights[b])
                nxt.append((first, out & mask_out[b], hole | mask_in[b]))
            nxt.append((poly, out & mask_out[upper], hole | mask_in[upper]))
        locate.cache_clear()
        polys = nxt
    return [(poly, out & hole) for poly, out, hole in polys]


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


def verify(slow=False):
    polys = chambers()
    assert len(polys) == 16245
    weights = (Path(__file__).parent / "weights.txt").read_text().splitlines()
    assert len(weights) == len(polys)
    unit = 3145728
    count = 0
    endpoints = defaultdict(int)

    def record(k, p, v):
        endpoints[k, p] += v
        endpoints[k, bar(p)] -= v

    for index, ((poly, mask), row) in enumerate(zip(polys, weights)):
        check_cell(poly)
        coeff = list(map(int, row.split()))
        assert len(coeff) == 42 and all(x == 0 or 36142 <= x <= 1207103 for x in coeff)
        assert all(sum(coeff[i::3]) == unit for i in range(3))
        if slow:
            # 再取顶点均值独立检验，直接用乘过顶点数的坐标。
            m = len(poly)
            center = tuple(map(sum, zip(*(p for p, line in poly))))
            outer, inner = mul(2 * m, C), mul(m, C)
        for h, (d, weight) in enumerate(zip(DIRECTIONS, coeff)):
            legal = bool(mask & (1 << h))
            if slow:
                x = add(center, mul(m, d))
                projections = [rot(k, x) for k in range(N)]
                at_center = (all(sign(add(u, outer)) > 0 for u in projections)
                             and any(sign(sub(u, inner)) > 0 for u in projections))
                assert at_center == legal
            assert bool(weight) == legal, (index, h)
            if not weight:
                continue
            count += 1
            for i, (p, (j, e, b)) in enumerate(poly):
                start = poly[i - 1][0]
                record(e, rot(-j, add(start, d)), weight)
                record(e, rot(-j, add(p, d)), -weight)
    assert count == 377619
    result = {k: w for k, w in endpoints.items() if w}
    expected = {(1, mul(2*SCALE, root(10))): unit,
                (1, mul(2*SCALE, root(11))): -unit,
                (1, mul(-SCALE, root(10))): -unit,
                (1, mul(-SCALE, root(11))): unit}
    assert result == expected, (len(result), list(result.items())[:10])
    print("严格实流已核验", len(polys), "个源胞腔", count, "个正系数")
    print("剩余端点", result)


if __name__ == "__main__":
    verify("--slow" in sys.argv[1:])
