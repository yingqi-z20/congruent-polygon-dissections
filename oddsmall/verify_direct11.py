"""定理 34。正十一边形五等分，非等差的保向三元组。仅需 Python 标准库。"""

from fractions import Fraction as Q
from functools import cache
from math import gcd

import verify_gap as g
from verify_constants import check_pi, trig


def constants():
    """核对文中所有数值不等式。"""
    check_pi()
    C = trig(Q(4, 11), 0)[1]
    A0, A1 = trig(Q(1, 11), 0)
    B = trig(Q(1, 11), 1)[1]
    rt = Q("1.41421")
    assert rt**2 < 2 < Q("1.41422")**2
    assert C < Q(".41542") and A1 < Q(".9595")
    assert Q(1)-trig(Q(4, 11), 1)[0] < Q(".128")*rt/2
    assert B*trig(Q(".11"), 0)[1] < (A0-Q(".128"))*trig(Q(".11"), 1)[0]
    for s, a, gap in [(Q(0), Q(1), 30), (Q(".04"), Q(1), 33),
                       (Q(".016"), Q(".9595"), 32)]:
        r = rt/(2*C)
        assert r > Q("1.7")
        for _ in range(6):
            r = (rt+s*(1+r*r-Q("1.41422")*C*r))/(2*C)
        assert (2*a-s*(1+r*r))/(2*r*(1-s)) < trig(Q(gap, 100), 0)[0]
    # c>0 的两段。负方向由共轭取得。
    for j, l, u in [(3, 100, 170), (5, 210, 245)]:
        alpha = Q(j, 11)
        err = max(abs(Q(t, 500)-alpha) for t in (l, u))
        assert Q(".96")*trig(err, 0)[0]+Q(".04")*trig(alpha, 0)[0] > A1
    assert trig(Q(".04"), 0)[0] > A1+Q(".032")


@cache
def feasible(V):
    """投影退化成点或直线时，使用同余条件和定理 20、23 的有限图。"""
    x, y, _, h = V[0]
    for u, v, _, w in V[1:]:
        if u*h == x*w and v*h == y*w:
            continue
        a, b, c = g.hom(y*w-h*v, h*u-x*w, x*v-y*u)
        if any(a*i+b*j+c*d for i, j, _, d in V):
            return True
        if (a-b) % 3:
            return False
        return not (gcd(a, b) in (2, 3) and (a == b or a == -2*b or b == -2*a))
    a, b, h = g.hom(x, y, h)
    return (h % 3 == 0 and a*b*(a-b) % 3 != 0 and h > 42 and h != 48
            and all(3*i % h for i in [a, b, a-b]))


def column(i, j, sign):
    return (i, j, sign), (i+sign, j, sign), (i, j+sign, sign)


def options(i, j, sign):
    return column(i-sign, j, sign), column(i, j-sign, sign), column(i, j, sign)


def labels(B, i, j, eps, G):
    """检查 L 的占用限制。eps=0 是全局空隙界，eps=±1 是中心的符号。"""
    lo = min((i*x+j*y)//d for x, y, _, d in B[0])
    hi = max((i*x+j*y)//d for x, y, _, d in B[0])
    if eps == 0:
        # 若存在大于 1/4 周的空隙，从空隙的起点开始取角。
        for k in range(lo-1, hi+1):
            D = g.slab(B, (4*i, 4*j, 0, -4*k-1), (-4*i, -4*j, 0, 4*k+4))
            if D and any(4*(i*x+j*y) > (4*k+1)*d for x, y, _, d in D[0]):
                yield D
        return
    for k in range(lo, hi+1):
        left, right = (1, 10) if eps == 1 else (2, 11)
        D = g.slab(B, (11*i, 11*j, 0, -11*k-left), (-11*i, -11*j, 0, 11*k+right))
        if D:
            if G != 30:
                yield D
            elif eps == 1:
                for a, b in [(0, 100), (170, 210), (245, 755), (790, 830), (900, 1000)]:
                    E = g.slab(D, (1000*i, 1000*j, 0, -1000*k-a),
                               (-1000*i, -1000*j, 0, 1000*k+b))
                    if E:
                        yield E
            else:
                for a in range(12):
                    E = g.slab(D, (550*i, 550*j, 0, -550*k-50*a+14),
                               (-550*i, -550*j, 0, 550*k+50*a+14))
                    if E:
                        yield E
        # 允许整周重合。
        r = (i, j, 0, -k)
        D = g.slab(B, r, g.neg(r))
        if D:
            yield D


def sectors(B, i, j, sign, eps, G):
    """q^+ 和 q^- 的投影距离条件。"""
    if not eps:
        yield B
        return
    i *= sign
    j *= sign
    l, u = (9, 11) if sign == -1 and eps == -1 else (0, 0)
    lo = min((200*(i*x+j*y)-100*t+2*l*d)//(200*d) for x, y, t, d in B[0])
    hi = max((200*(i*x+j*y)-100*t+2*u*d)//(200*d) for x, y, t, d in B[0])
    for k in range(lo, hi+1):
        D = g.slab(B, (200*i, 200*j, -100, -200*k-G+2*u),
                   (-200*i, -200*j, 100, 200*k+200-G-2*l))
        if D:
            yield D


def run(radius, eps, G, initial, observe=None):
    count = 0

    def visit(used, pending, B):
        nonlocal count
        if not feasible(B[0]):
            return
        count += 1
        if observe:
            observe(used, pending, B[0])
        assert pending, (radius, eps, G, B)
        best = None
        for r in sorted(pending, key=lambda t: (g.weight(t), t)):
            good = [col for col in options(*r) if not used.intersection(col)]
            if not good:
                return
            if best is None or len(good) < len(best):
                best = good
                if len(best) == 1:
                    break
        for col in best:
            cells = list(sectors(B, *col[0], eps, G))
            left = pending.copy()
            for i, j, s in col:
                if (i, j, s) in left:
                    left.remove((i, j, s))
                    continue
                if (i, j, -s) in used:
                    continue
                if g.weight((i, j)) <= radius:
                    left.add((i, j, -s))
                cells = [D for cell in cells for D in labels(cell, i, j, eps, G)]
                if not cells:
                    break
            for D in cells:
                visit(used.union(col), left, D)

    visit(set(), {(0, 0, 1), (0, 0, -1)}, initial)
    print("radius", radius, "sign", eps, "G", G, "visited", count, "surviving", 0)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请启用断言")
    constants()
    initial = g.initial()
    # 与定理 23 不同，第三变量的两个端点都保留。
    strict = g.STRICT
    try:
        g.STRICT = strict[:3]
        for args in [(11, 0, 0), (14, 1, 30), (13, 1, 33), (9, -1, 30), (10, -1, 32)]:
            run(*args, initial)
    finally:
        g.STRICT = strict
