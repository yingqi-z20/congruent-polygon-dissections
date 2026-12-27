"""正九边形 21 等分的严格正流。仅用 Python 标准库和整数算术。"""
from collections import defaultdict
from functools import cache
from pathlib import Path
import gzip
from field import *


def bounded(x, h):
    return sg(plus(h,x)) >= 0 and sg(minus(h,x)) >= 0


def heights():
    # Every supporting line of a target region, pulled back by every shift.
    shifts = {dot2(t) for t in STEPS}
    assert len(shifts) == 9 and O in shifts
    hs = {minus(times(s,h), t)
          for h in (O,TA,TB,TC,TH,T) for s in (-1,1) for t in shifts}
    hs = {h for h in hs if bounded(h,TA)}
    g1,g2 = (-2,-1,1), (2,0,-1)
    def conj(g,q,r):
        return plus(times(q,g),times(r,mul(g,g)))
    for q in range(-48,49):
        for r in range(-48,49):
            d = (0,q,r)
            h1,h2 = conj(g1,q,r),conj(g2,q,r)
            c = -estimate(d)//(Q*Q)
            assert sg(plus(d,times(c+2,E)))>0 and sg(plus(d,times(c-1,E)))<0
            for p in range(max(-48,c-13),min(48,c+13)+1):
                t = times(p,E)
                if (bounded(plus(t,h1),(H1,0,0)) and
                        bounded(plus(t,h2),(H2,0,0))):
                    h = times(18,(p,q,r))
                    if bounded(h,TA):
                        hs.add(h)
    hs = sorted(hs,key=estimate)
    assert sg(minus((180,0,0),TA))>0
    assert all(sg(minus(b,a))>0 for a,b in zip(hs,hs[1:]))
    assert len(hs)==1133
    return hs


def intersect(x, y, hx, hy):
    """The endpoints have opposite signs for the cutting linear form."""
    a,b,c = minus(hx,hy)
    h = a+3*c
    adj = (h*h - b*(3*b+c), c*(3*b+c)-b*h, b*b-c*h)
    det = a*adj[0]+c*adj[1]+b*adj[2]
    assert det and mul((a,b,c),adj)==(det,0,0)
    t = by(mul(hx,adj),sub(y,x))
    assert all(k%det==0 for k in t)
    return add(x, tuple(k//det for k in t))


def cut(poly,j,h):
    lo,hi = [],[]
    x = poly[-1]
    hx = minus(height(j,x),h)
    sx = sg(hx)
    for y in poly:
        hy = minus(height(j,y),h)
        sy = sg(hy)
        if sx*sy<0:
            p = intersect(x,y,hx,hy)
            lo.append(p)
            hi.append(p)
        if sy<=0:
            lo.append(y)
        if sy>=0:
            hi.append(y)
        x,hx,sx = y,hy,sy
    assert len(lo)>=3 and len(hi)>=3
    return lo,hi


def partition():
    hs = heights()
    # Find the first strictly higher level with exact sign tests.
    @cache
    def above(v):
        a,b = 0,len(hs)
        while a < b:
            mid = (a+b)//2
            if sg(minus(v,hs[mid]))<0:
                b = mid
            else:
                a = mid+1
        return a

    def visit(poly,j):
        if j == 9:
            yield poly
            return
        vals = [height(j,x) for x in poly]
        low = high = vals[0]
        for v in vals[1:]:
            if sg(minus(v,low))<0:
                low = v
            if sg(minus(v,high))>0:
                high = v
        i = above(low)
        while i < len(hs) and sg(minus(high,hs[i]))>0:
            subpoly,poly = cut(poly,j,hs[i])
            yield from visit(subpoly,j+1)
            i += 1
        yield from visit(poly,j+1)

    for p in TRAPS:
        yield from visit(p,0)


def orientation(p,q,r):
    x,y = sub(q,p), sub(r,q)
    return sg(minus(mul(x[:3],y[3:]),mul(x[3:],y[:3])))


DEN = 201326592
ALL = (1<<36)-1
SH = tuple(tuple(height(j,t) for t in STEPS) for j in range(9))
PROJ = sorted({minus(times(s,h),t) for h in (TA,TB,TC,TH,T)
               for s in (-1,1) for t in SH[0]},key=estimate)
assert all(sg(minus(b,a))>0 for a,b in zip(PROJ, PROJ[1:]))
assert all(set(row)==set(SH[0]) for row in SH)


@cache
def masks(j,b):
    # Twice a representative height in interval number b.
    if b == 0:
        r = times(2,minus(PROJ[0],E))
    elif b == len(PROJ):
        r = times(2,plus(PROJ[-1],E))
    else:
        r = plus(PROJ[b-1],PROJ[b])
    m,a,c,e,f = 0,0,0,0,0
    for i,w in enumerate(SH[j]):
        h = plus(r,times(2,w))
        if sg(plus(times(2,T),times((-1)**(j+i),h)))>0:
            m |= 1<<i
        if bounded(h,times(2,TA)):
            a |= 1<<i
        if bounded(h,times(2,TB)):
            c |= 1<<i
        if bounded(h,times(2,TC)):
            e |= 1<<i
        if bounded(h,times(2,TH)):
            f |= 1<<i
    return m,a,c,e,f


def valid(poly):
    x = ZERO
    for p in poly:
        x = add(x,p)
    n = len(poly)
    m = a = c = e = f = ALL
    for j in range(9):
        v = height(j,x)
        l,h = 0,len(PROJ)
        while l<h:
            b = (l+h)//2
            d = sg(minus(v,times(n,PROJ[b])))
            assert d
            if d>0:
                l = b+1
            else:
                h = b
        mj,aj,cj,ej,fj = masks(j,l)
        m &= mj
        a &= aj
        c &= cj
        e &= ej
        f &= fj
    result = m & (~a | c | (f & ~e))
    return [i for i in range(36) if result>>i & 1]


def line(x,y):
    # With a suitable rotation the edge is vertical (r=0) or horizontal (r=1).
    d = sub(y,x)
    for j in range(9):
        u = rot(j,d)
        if dot2(u)==O:
            return 0,j
        if u[3:]==O:
            return 1,j
    raise ValueError("边线方向不在预定集合中")


SHIFTS = tuple(tuple(rot(j,t) for t in STEPS) for j in range(18))


def enter(records,poly,entries):
    """entries has tuples (target layer, shift index or None, numerator)."""
    for k,q in enumerate(poly):
        p = poly[k-1]
        assert orientation(poly[k-2],p,q)>0
        r,j = line(p,q)
        tab = records[r]
        pp = rot(j,p), rot(j+9,p)
        qq = rot(j,q), rot(j+9,q)
        for layer,ref,i,w in entries:
            u = (layer+j)%2
            d = ZERO if i is None else SHIFTS[j+9*u][i]
            a,b = add(pp[u],d), add(qq[u],d)
            if ref:
                a,b = bar(b),bar(a)
            tab[a] += w
            tab[b] -= w


def verify():
    records = (defaultdict(int),defaultdict(int))
    enter(records,(ZERO,OUTER,rot(2,OUTER)),[(0,False,None,-DEN)])
    for p in TRAPS:
        enter(records,p,[(b,s,None,DEN) for b in (0,1) for s in (False,True)])
    count,pos,lo,hi = 0,0,DEN,0
    path = Path(__file__).with_name("weights.txt.gz")
    with gzip.open(path,"rt",encoding="ascii") as src:
        for poly in partition():
            ids = valid(poly)
            row = list(map(int,next(src).split()))
            assert len(row)==len(ids), (count,ids,row)
            sums = [0,0,0]
            entries = []
            for i,a in zip(ids,row):
                assert 0<a<DEN
                sums[HUE[i]] += a
                entries.append((i%2,i>=18,i,a))
            assert sums==[DEN]*3, (count,sums)
            lo,hi = min(lo,min(row)),max(hi,max(row))
            enter(records,poly,entries)
            count += 1
            pos += len(row)
        assert not src.read().strip()
    assert (count,pos,lo,hi)==(348028,4686896,20811,201258538)
    for tab in records:
        for x,v in tab.items():
            assert v==0, (x,v,tab.get(bar(x),0))
    print("OK",count,"chambers,",pos,"positive entries,",lo,"to",hi,
          "over",DEN,", all target endpoint differences vanish.")


if __name__=="__main__":
    verify()
