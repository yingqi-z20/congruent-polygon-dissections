"""定理 36。正十三边形五等分，排除三个同心且保向非等差角。"""

from fractions import Fraction as Q
from functools import cache

import verify_direct11 as prior
import verify_gap as g
from verify_constants import check_pi, trig

if not __debug__:
    raise RuntimeError("请启用断言")

# 行号、符号、夹角下界 G/100、零角两侧的禁区和位移上界。
# 禁区顺次是正向和负向，以 1/130 周为单位。第一组不检查夹角。
TESTS = [(1, 1, 0, 30, 3, None, 12),
         (2, 1, 33, 10, 10, Q(".032"), 13),
         (3, 1, 36, 10, 10, None, 14),
         (4, -1, 33, 20, 0, Q(".027"), 12),
         (5, -1, 36, 20, 0, None, 14)]
ALLOWED = {
    1: [(0, 1), (76, 83), (148, 172), (213, 787), (828, 852), (917, 924), (999, 1000)],
    -1: [(0, 1), (76, 80), (153, 163), (224, 253), (288, 791), (826, 855),
         (916, 926), (999, 1000)]
}


@cache
def cos(x):
    x %= 2
    if x > 1:
        return cos(2-x)
    if x > Q(1, 2):
        lo, hi = cos(1-x)
        return -hi, -lo
    if x == Q(1, 2):
        return Q(0), Q(0)
    return trig(x, 0, 18)


def constants():
    check_pi()
    A = cos(Q(1, 13))[1]
    C = cos(Q(5, 13))[1]
    rt = Q("1.41421")
    assert rt**2 < 2 < Q("1.41422")**2
    for k, lim in [(4, Q(".251")), (5, Q(".092"))]:
        assert 2*(1-trig(Q(k, 13), 1, 18)[0]) < lim*rt
    # T=arg(exp(i*pi*t)-s)/pi 的界。
    for t, lim, s in [(Q(2, 13), Q(27, 130), Q(".251")),
                      (Q(1, 13), Q(".09"), Q(".092"))]:
        assert trig(lim-t, 1, 18)[0] > s*trig(lim, 1, 18)[1]
    for s, a, gap in [(Q(0), Q(1), 33), (Q(".032"), Q(1), 36), (Q(".027"), A, 36)]:
        b = rt/(2*C)
        assert b > Q("1.99")
        for _ in range(6):
            b = (rt+s*(1+b*b-Q("1.41422")*C*b))/(2*C)
        assert (2*a-s*(1+b*b))/(2*b*(1-s)) < cos(Q(gap, 100))[0]

    for _, sign, _, _, _, s, _ in TESTS:
        if s is None:
            continue
        arcs = ALLOWED[sign]
        assert arcs[0][0] == 0 and arcs[-1][-1] == 1000
        for (_, a), (b, _) in zip(arcs, arcs[1:]):
            assert 0 < b-a < 500

            def high(j):
                angle = Q(2*j+1, 13)
                normal = angle+(Q(12, 13) if sign == -1 else 0)
                for x in [Q(a, 500), Q(b, 500)]:
                    base = cos(x-angle)[0]
                    diff = (cos(normal)[0]-cos(x-normal)[1] if sign == 1
                            else cos(x-normal)[0]-cos(normal)[1])
                    if min(base, base+s*diff) <= A:
                        return False
                return True
            assert any(high(j) for j in range(13)), (a, b)


@cache
def feasible(V):
    if not prior.feasible(V):
        return False
    # 两个保向角相差 120 度的直线。
    for k in (1, 2):
        for i, j in [(1, 0), (0, 1), (-1, 1)]:
            if all(3*(i*x+j*y) == k*h for x, y, _, h in V):
                return False
    return True


def labels(B, i, j, sign, F, R, s):
    lo = min((i*x+j*y)//d for x, y, _, d in B[0])
    hi = max((i*x+j*y)//d for x, y, _, d in B[0])
    for k in range(lo, hi+1):
        D = g.slab(B, (130*i, 130*j, 0, -130*k-F), (-130*i, -130*j, 0, 130*k+130-R))
        if D:
            if s is None:
                yield D
            else:
                for a, b in ALLOWED[sign]:
                    E = g.slab(D, (1000*i, 1000*j, 0, -1000*k-a),
                               (-1000*i, -1000*j, 0, 1000*k+b))
                    if E:
                        yield E
        r = (i, j, 0, -k)
        D = g.slab(B, r, g.neg(r))
        if D:
            yield D


def sectors(B, i, j, column_sign, sign, G):
    if not G:
        yield B
        return
    i *= column_sign
    j *= column_sign
    l, u = (7, 9) if column_sign == -1 and sign == -1 else (0, 0)
    lo = min((200*(i*x+j*y)-100*t+2*l*d)//(200*d) for x, y, t, d in B[0])
    hi = max((200*(i*x+j*y)-100*t+2*u*d)//(200*d) for x, y, t, d in B[0])
    for k in range(lo, hi+1):
        D = g.slab(B, (200*i, 200*j, -100, -200*k-G+2*u),
                   (-200*i, -200*j, 100, 200*k+200-G-2*l))
        if D:
            yield D


def run(no, sign, G, F, R, s, radius, initial):
    count = 0

    def visit(used, pending, B):
        nonlocal count
        if not feasible(B[0]):
            return
        count += 1
        assert pending, (no, B)
        best = None
        for r in sorted(pending, key=lambda t: (g.weight(t), t)):
            good = [col for col in prior.options(*r) if not used.intersection(col)]
            if not good:
                return
            if best is None or len(good) < len(best):
                best = good
                if len(best) == 1:
                    break
        for col in best:
            cells = list(sectors(B, *col[0], sign, G))
            left = pending.copy()
            for i, j, side in col:
                if (i, j, side) in left:
                    left.remove((i, j, side))
                    continue
                if (i, j, -side) in used:
                    continue
                if g.weight((i, j)) <= radius:
                    left.add((i, j, -side))
                cells = [D for cell in cells for D in labels(cell, i, j, sign, F, R, s)]
                if not cells:
                    break
            for D in cells:
                visit(used.union(col), left, D)

    visit(set(), {(0, 0, 1), (0, 0, -1)}, initial)
    print("row", no, "radius", radius, "sign", sign, "G", G, "visited", count, "surviving", 0)


if __name__ == "__main__":
    constants()
    initial = g.initial()
    strict = g.STRICT
    try:
        g.STRICT = strict[:3]
        for args in TESTS:
            run(*args, initial)
    finally:
        g.STRICT = strict
