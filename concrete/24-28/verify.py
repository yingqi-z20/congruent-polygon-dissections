"""正二十四边形 28 等分的正权重。切室与分圆算术参考 hexagon/twentyfour30/verify.py。"""
import gzip
from bisect import bisect_left, bisect_right
from functools import cache
from math import isqrt
from pathlib import Path
from struct import Struct
from field24 import *

UNIT = 824633720832
Q = 10**14
S2, S3, S6 = [isqrt(k*Q**2) for k in (2, 3, 6)]


def raw(x):
    """排序用的 4Q Re(x) 的近似，实际顺序以精确符号核实。"""
    a, b = 4*x[0]+2*x[4], x[1]+2*x[3]-x[5]+x[7]
    c, d = 2*x[2], x[1]+x[5]-x[7]
    return a*Q + b*S2 + c*S3 + d*S6


def reflect(x):
    return rot(bar(x), 1)



D = tuple(map(proj, DIRECTIONS))


def grid():
    def small(x,m):
        return sign(sub(norm2(x),scale(norm2(RAD),4*m*m)))<=0

    src_grid = [{scale(H,k) for k in (-5,-2,0,2,5)} for _ in range(4)]
    dst_grid = [{scale(H,k) for k in (-7,-5,-2,0,2,5,7)} for _ in range(3)]
    for _ in range(3):
        a = [row.copy() for row in src_grid]
        b = [row.copy() for row in dst_grid]
        for i,d in enumerate(D):
            c,t = src(i),i%3
            a[c].update(x for h in dst_grid[t] for x in [sub(h,d)] if small(x,5))
            b[t].update(x for h in src_grid[c] for x in [add(h,d)] if small(x,7))
        src_grid,dst_grid = a,b
    assert list(map(len,src_grid))==[377,385,377,385]
    for c,s in enumerate(src_grid):
        assert s==src_grid[(2-c)%4] and s==set(map(neg,s))
        assert all(reflect(x)==x for x in s)
        seq = sorted(s,key=raw)
        assert all(sign(sub(y,x))>0 for x,y in zip(seq,seq[1:]))
        yield seq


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



def chambers(c,all_heights):
    # The 15-degree wedge has boundary normals U^j exp(pi i / 24), j=6 and j=5 (up to sign).
    H5 = scale(H,5)
    sector = [(ZERO,(6,ZERO)), (midpoint(-1,5),(5,ZERO)),
              (point(0,5),(-1,rot(H5,-1))), (midpoint(0,5),(0,H5))]
    polys = [sector]
    for j in range(12):
        heights = all_heights[(c-j) % 4]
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

    for poly in polys:
        p = tuple(map(sum,zip(*(p for p,line in poly))))
        n = len(poly)
        if any(sign(sub(proj(rot(p,i)),scale(H,n*2)))>0 for i in (0,1)):
            yield poly,p,n


def check_cell(poly):
    for i, (p, (j, b)) in enumerate(poly):
        prev = poly[i-1][0]
        for x in (prev, p):
            assert add(x, rot(bar(x), 2*j+1)) == b
        other = poly[(i+1) % len(poly)][0]
        assert cross_sign(sub(p, prev), sub(other, p)) > 0



# For ray j, only the directions available on layer c-j can matter.
BREAKS = []
KEYS = []
ALL = (1<<48)-1
for c in range(4):
    row = sorted({sub(scale(H,k),proj(v)) for i,v in enumerate(DIRECTIONS)
                  if src(i)==c for k in (-7,-5,-2,2,5,7)}, key=raw)
    assert all(sign(sub(y,x))>0 for x,y in zip(row,row[1:]))
    BREAKS.append(row)
    KEYS.append(list(map(raw,row)))


@cache
def masks(c,j,idx):
    # p is twice a strict interior value in the relevant projection interval.
    br = BREAKS[(c-j)%4]
    assert 0<idx<len(br)
    p = add(br[idx-1],br[idx])
    m = [0,0,0]
    for i,d in enumerate(DIRECTIONS):
        if src(i)!=c:
            continue
        t = add(p,scale(proj(rot(d,-j)),2))
        for k,r in enumerate((2,5,7)):
            if sign(sub(scale(H,2*r),t))>0 and sign(add(scale(H,2*r),t))>0:
                m[k] |= 1<<i
    return m


def legal(c,p,n):
    a = b = d = ALL
    for j in range(12):
        h = proj(rot(p,-j))
        u = (c-j)%4
        row = BREAKS[u]
        k = bisect_left(KEYS[u],raw(h)//n)
        assert 0<k<len(row)
        assert sign(sub(h,scale(row[k-1],n)))>0 and sign(sub(scale(row[k],n),h))>0, (c,p,n,j,k)
        t,v,w = masks(c,j,k)
        a &= t
        b &= v
        d &= w
    ans = a | (d & ~b)
    return [i for i in range(48) if src(i)==c and (ans>>i)&1]


SHIFT = tuple(tuple(rot(x,-j) for x in DIRECTIONS) for j in range(12))


def verify():
    pack = Struct("<8i")
    data = [{} for _ in range(3)]
    def record(row,key,value):
        new = row.get(key,0)+value
        if new:
            row[key] = new
        else:
            del row[key]

    heights = list(grid())
    count = total = 0
    lo,hi = UNIT,0
    with gzip.open(Path(__file__).with_name("weights.txt.gz"),"rt",encoding="ascii") as f:
        for c in (0,2):
            for poly,p,n in chambers(c,heights):
                check_cell(poly)
                ids = legal(c,p,n)
                a = list(map(int,next(f).split()))
                assert len(ids)==len(a) and sum(a)==UNIT,(count,c,ids,a)
                assert 0<min(a)<=max(a)<UNIT
                lo,hi = min(lo,min(a)),max(hi,max(a))
                count += 1
                total += len(a)
                for k,(x,(j,l)) in enumerate(poly):
                    y = poly[k-1][0]
                    j %= 12
                    u,w = rot(y,-j),rot(x,-j)
                    # j and j+12 are equivalent after including the half-turn.
                    for i,b in zip(ids,a):
                        t = (i-j)%3
                        shift = SHIFT[j][i]
                        record(data[t],pack.pack(*add(u,shift)),b)
                        record(data[t],pack.pack(*add(w,shift)),-b)
            print("processed layer",c,count,total,flush=True)
        assert not f.read().strip()
    print("checked",count,total,lo,hi,flush=True)
    assert (count,total)==(337028,1950888)
    assert (lo,hi)==(103666864,590402144660)
    sums = [{} for _ in range(3)]
    for t,row in enumerate(data):
        for key,b in row.items():
            v = pack.unpack(key)
            for x in (v,neg(v)):
                record(sums[t],pack.pack(*x),b)
                record(sums[(1-t)%3],pack.pack(*reflect(x)),-b)
    for row in sums:
        assert len(row)==12
        for k in (-7,-5,-2,2,5,7):
            b = UNIT if abs(k)!=5 else -UNIT
            record(row,pack.pack(*point(0,k)),-b)
            record(row,pack.pack(*point(1,k)),b)
        assert not row
    print("OK source, support, positivity and target at all three layers.")


if __name__=="__main__":
    verify()
