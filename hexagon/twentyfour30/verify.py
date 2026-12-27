"""正二十四边形 30 等分的严格正实流证书。仅需标准库。"""

import gzip
from bisect import bisect_left, bisect_right
from functools import cache
from math import isqrt
from pathlib import Path
from struct import Struct
from field24 import (ZERO, ONE, U, SCALE, DIRECTIONS, rot, bar,
                     add, sub, neg, scale, norm2, cross_sign, sign)


UNIT = 3221225472
Q = 10**14
S2, S3, S6 = [isqrt(k*Q**2) for k in (2, 3, 6)]


def raw(x):
    """排序用的 4Q Re(x) 的近似，实际顺序以精确符号核实。"""
    a, b = 4*x[0]+2*x[4], x[1]+2*x[3]-x[5]+x[7]
    c, d = 2*x[2], x[1]+x[5]-x[7]
    return a*Q + b*S2 + c*S3 + d*S6


def reflect(x):
    return rot(bar(x), 1)


def proj(x):
    return add(x, reflect(x))


H = scale(add(ONE, U[1]), SCALE)
D = tuple(map(proj, DIRECTIONS))


def grid():
    # 高度 h 以 2R h 存储，R=exp(i pi/24)，因而均在 Z[U] 中。
    def small(x, m):
        return sign(sub(norm2(x), scale(ONE, (2*m*SCALE)**2))) <= 0

    s = [{scale(H, k) for k in (-3, -2, 2, 3)} for _ in range(4)]
    t = s[0] | {scale(H, 5), scale(H, -5)}
    for _ in range(3):
        a = [s[i] | {x for h in t for d in D[i::4]
                     for x in [sub(h, d)] if small(x, 3)}
             for i in range(4)]
        t = t | {x for j, d in enumerate(D) for h in s[j % 4]
                 for x in [add(h, d)] if small(x, 5)}
        s = a
    for i in (0, 2):
        s[i].add(ZERO)
    assert list(map(len, s)) == [189, 220, 193, 220]
    for i in range(4):
        assert all(reflect(x) == x for x in s[i])
        assert s[i] == {neg(x) for x in s[i]} == set(s[(-i) % 4])
        s[i] = sorted(s[i], key=raw)
        assert all(sign(sub(y, x)) > 0 for x, y in zip(s[i], s[i][1:]))
    return s


# 直线 (j, b) 的方程为 x + U^(2j+1) bar(x) = b。
@cache
def meet(l1, l2):
    j, b = l1
    k, c = l2
    h = 2*(j-k)
    assert h % 24
    y = sub(b, rot(c, h))
    # (1-U^h) (11+10 U^h+...+U^(10h)) = 12。
    a = ZERO
    for v in range(11, 0, -1):
        a = add(a, scale(rot(y, (11-v)*h), v))
    assert all(x % 12 == 0 for x in a)
    p = tuple(x // 12 for x in a)
    assert sub(p, rot(p, h)) == y
    return p


def cut(poly, j, h):
    """把凸多边形按第 j 个法向切为前后两块。顶点附带入边所在直线。"""
    line = (j, rot(h, j))
    first, second = [], []
    prev = sign(sub(proj(rot(poly[-1][0], -j)), h))
    for p, edge in poly:
        cur = sign(sub(proj(rot(p, -j)), h))
        if prev * cur < 0:
            q = meet(edge, line)
            first.append((q, edge if prev < 0 else line))
            second.append((q, edge if prev > 0 else line))
        if cur <= 0:
            first.append((p, line if not cur and prev > 0 else edge))
        if cur >= 0:
            second.append((p, line if not cur and prev < 0 else edge))
        prev = cur
    assert min(len(first), len(second)) >= 3
    return first, second


def chambers():
    # 源扇区的外侧边界连同原点，在三条内侧边界依次切下三块。
    H3 = scale(H, 3)
    mid = scale(add(ONE, U[1]), 3*SCALE//2)
    sector = [(ZERO, (8, ZERO)), (mid, (6, ZERO)),
              (scale(U[1], 3*SCALE), (0, H3)),
              (scale(U[2], 3*SCALE), (1, rot(H3, 1))),
              (rot(mid, 2), (2, rot(H3, 2)))]
    polys = []
    for j in range(3):
        sector, piece = cut(sector, j, scale(H, 2))
        polys.append(piece)

    all_heights = grid()
    for j in range(12):
        heights = all_heights[-j % 4]
        keys = list(map(raw, heights))

        @cache
        def locate(p):
            x = proj(rot(p, -j))
            lo = bisect_left(keys, raw(x))
            hi = bisect_right(keys, raw(x))
            assert lo == 0 or sign(sub(x, heights[lo-1])) > 0
            assert hi == len(heights) or sign(sub(heights[hi], x)) > 0
            assert lo == hi or sign(sub(x, heights[lo])) == 0
            return lo, hi

        nxt = []
        for poly in polys:
            ranges = [locate(p) for p, _ in poly]
            lower = min(hi for lo, hi in ranges)
            upper = max(lo for lo, hi in ranges)
            for h in heights[lower:upper]:
                piece, poly = cut(poly, j, h)
                nxt.append(piece)
            nxt.append(poly)
        locate.cache_clear()
        polys = nxt
    meet.cache_clear()
    assert len(polys) == 62554
    return polys


def check_cell(poly):
    for i, (p, (j, b)) in enumerate(poly):
        prev = poly[i-1][0]
        for x in (prev, p):
            assert add(x, rot(bar(x), 2*j+1)) == b
        other = poly[(i+1) % len(poly)][0]
        assert cross_sign(sub(p, prev), sub(other, p)) > 0


def legal(center, m, d):
    y = add(center, scale(d, m))
    values = [proj(rot(y, j)) for j in range(12)]
    values = [v if sign(v) >= 0 else neg(v) for v in values]
    # 直接逐一比较 12 个方向和三个阈值。无需依赖近似排序。
    for r in (2, 3, 5):
        a = scale(H, r*m)
        sides = (sign(sub(v, a)) for v in values)
        if all(q < 0 for q in sides):
            return r != 3
    return False


def verify():
    cells = chambers()
    pack = Struct("<8i")
    endpoints = {}

    def record(p, w):
        key = pack.pack(*p)
        value = endpoints.get(key, 0) + w
        if value:
            endpoints[key] = value
        else:
            del endpoints[key]

    count = 0
    low, high = UNIT, 0
    with gzip.open(Path(__file__).parent / "weights.txt.gz", "rt", encoding="ascii") as f:
        for index, poly in enumerate(cells):
            check_cell(poly)
            coeff = list(map(int, f.readline().split()))
            assert len(coeff) == 6 and all(0 <= x < UNIT for x in coeff)
            assert sum(coeff) == UNIT
            center = tuple(map(sum, zip(*(p for p, line in poly))))
            for d, weight in zip(DIRECTIONS[::4], coeff):
                assert bool(weight) == legal(center, len(poly), d), index
                if not weight:
                    continue
                count += 1
                low, high = min(weight, low), max(weight, high)
                for i, (p, (j, b)) in enumerate(poly):
                    record(rot(add(poly[i-1][0], d), -j), weight)
                    record(rot(add(p, d), -j), -weight)
        assert not f.read()
    assert (count, low, high) == (306679, 2625968, 2367105422)
    original, endpoints = endpoints, {}
    for key, w in original.items():
        p = pack.unpack(key)
        for x in (p, neg(p)):
            record(x, w)
            record(reflect(x), -w)
    assert len(endpoints) == 12
    for r in (2, 3, 5):
        w = -UNIT if r == 3 else UNIT
        for s in (r, -r):
            record(scale(ONE, s*SCALE), -w)
            record(scale(U[1], s*SCALE), w)
    assert not endpoints
    print("源室", len(cells), "合法权数", count, "分母", UNIT)
    print("分子范围", low, high, "全部源约束及目标带符号端点记录核验通过。")


if __name__ == "__main__":
    verify()
