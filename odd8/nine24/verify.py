"""正九边形 24 等分中的严格实流。只用 Python 标准库和整数运算。"""

from bisect import bisect_left, bisect_right
from collections import defaultdict
from functools import cache
from pathlib import Path


if not __debug__:
    raise RuntimeError("请去掉 -O，复核需要启用 assert")


# 环 Z[U]，U=exp(2*pi*i/9)，幂基 1,...,U^5，U^6=-U^3-1。
ZERO = (0,) * 6
ONE = (1, 0, 0, 0, 0, 0)


def mul(c, x):
    return tuple(c * a for a in x)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def rot(k, x):
    """乘 U^k。"""
    k %= 9
    p = x + (0, 0, 0)
    a, b, c, d, e, f, g, h, i = p[-k:] + p[:-k]
    return (a - g, b - h, c - i, d - g, e - h, f - i)


def bar(x):
    a, b, c, d, e, f = x
    return (a - d, -c, -b, -d, f - c, e - b)


def root(k):
    return rot(k, ONE)


# u=U+U^-1=2*cos(40°)，它是 u^3-3u+1 在 (1,2) 中的唯一根。
# 若输入很大，下面的区间二分仍会继续直至严格区分符号。
def cubic(p, q):
    return p**3 - 3 * p * q**2 + q**3


Q = 10**14
L = 153208888623795
assert Q < L < 2 * Q and cubic(L, Q) < 0 < cubic(L + 1, Q)


def real_coeffs(x):
    """返回 2 Re(x) 关于 1,u,u² 的系数。"""
    a, b, c, d, e, f = x
    return (2 * a - 2 * c - d + 2 * (e + f), b - e - f, c - e - f)


def sign(x):
    """Re(x) 的严格符号。三次式无有理根，故三个系数不全零就不会是零。"""
    a, b, c = real_coeffs(x)
    if not (a or b or c):
        return 0
    p, q = L, Q
    while True:
        t = a * q**2 + b * p * q + c * p**2
        err = abs(b) * q + abs(c) * (2 * p + 1)
        if abs(t) > err:
            return 1 if t > 0 else -1
        p, q = 2 * p, 2 * q
        if cubic(p + 1, q) < 0:
            p += 1


def raw(x):
    """排序用整数近似。另以 sign 逐对检查顺序。"""
    a, b, c = real_coeffs(x)
    return a * Q**2 + b * L * Q + c * L**2


# 点储为 18 倍坐标，网格截距也储为 18 倍。
# c=cos(pi/9)，v=i*cot(2*pi/9)=(1+U²)/(1-U²)。
C = mul(-9, add(root(4), root(-4)))
S = add(add(ONE, root(2)), root(4))
V = mul(6, sub(add(S, rot(2, S)), add(rot(3, S), rot(5, S))))
assert sub(V, rot(2, V)) == mul(18, add(ONE, root(2)))
assert bar(V) == mul(-1, V)
assert bar(C) == C
DIRECTIONS = tuple(rot(k, mul(s, V)) for s in (1, -1) for k in range(9))


def real_part(x):
    r = add(x, bar(x))
    assert all(a % 2 == 0 for a in r)
    return tuple(a // 2 for a in r)


def grid():
    # 每一轮偏移，包括零偏移，恰有九种不同值。
    shifts = {real_part(z) for z in DIRECTIONS}
    assert len(shifts) == 9 and ZERO in shifts
    two = mul(36, ONE)
    s = {C, mul(-1, C), mul(2, C)}
    for _ in range(4):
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
    # a^18=1，(1-a)(17+16a+...+a^16)=18。
    r, acc = sub(b, times_a(c)), ZERO
    for m in range(17, 0, -1):
        acc = add(acc, mul(m, r))
        r = times_a(r)
    assert all(v % 18 == 0 for v in acc)
    p = tuple(v // 18 for v in acc)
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
    sector = [(ZERO, (5, -1, ZERO)),
              (mul(18, ONE), (0, -1, ZERO)),
              (mul(9, add(ONE, root(1))), grid_line(5, C))]
    heights = grid()
    keys = list(map(raw, heights))
    polys = [sector]
    for j in (0, 8, 7, 6, 5, 4, 3, 2, 1):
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
    assert len(polys) == 10522
    weights = (Path(__file__).parent / "weights.txt").read_text().splitlines()
    assert len(weights) == len(polys)
    unit = 24576
    count = 0
    endpoints = defaultdict(int)

    def record(k, p, v):
        endpoints[k, p] += v
        endpoints[k, bar(p)] -= v

    for index, (poly, row) in enumerate(zip(polys, weights)):
        check_cell(poly)
        coeff = list(map(int, row.split()))
        assert len(coeff) == 18 and all(x == 0 or 288 <= x <= 23544 for x in coeff)
        assert all(sum(coeff[i::3]) == unit for i in range(3))
        # 在胞腔内部，18 条边的合法性均由建网截距决定。
        # 取顶点均值作检验，直接用乘过顶点数的坐标。
        m = len(poly)
        center = tuple(map(sum, zip(*(p for p, line in poly))))
        outer, inner = mul(2 * m, C), mul(m, C)
        for h, (d, weight) in enumerate(zip(DIRECTIONS, coeff)):
            x = add(center, mul(m, d))
            projections = [rot(k, x) for k in range(9)]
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
    assert count == 121703
    result = {k: w for k, w in endpoints.items() if w}
    expected = {(1, mul(36, root(4))): unit,
                (1, mul(36, root(5))): -unit,
                (1, mul(-18, root(4))): -unit,
                (1, mul(-18, root(5))): unit}
    assert result == expected, (len(result), list(result.items())[:10])
    print("严格实流已核验", len(polys), "个源胞腔", count, "个正系数")
    print("剩余端点", result)


if __name__ == "__main__":
    verify()
