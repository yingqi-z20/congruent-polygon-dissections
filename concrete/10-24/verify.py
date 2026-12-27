"""Independent integer verifier for the decagon in 24 congruent polygonal sets."""
from collections import defaultdict
from functools import cache, cmp_to_key
from pathlib import Path

if not __debug__:
    raise RuntimeError("Verification requires assertions. Remove -O and unset PYTHONOPTIMIZE.")

from field import (O,E,V,CORNER,HUE,BORDER,DIRECTIONS,add,sub,mul,times,neg,
                   plus,minus,cross,scale,rot,hx,hy,sign)

S=10
FULL=(12*S,0)
CUT=tuple(times(S,h) for h in BORDER)
DIR=tuple(scale(S,v) for v in DIRECTIONS)
P=(O,scale(12*S,E),scale(6*S,plus(E,rot(1,E))))
X=(O,((11*S//2,-S//2),(0,0)),scale(S,CORNER),scale(5*S//2,plus(E,rot(1,E))))
DEN=786432


def compare(x,y):
    return sign(sub(x,y))


def heights(d):
    h=CUT[d]
    line={h,neg(h)}
    if d:
        line.update((FULL,neg(FULL)))
    offsets=[hx(d,v) for v in DIR]+[(0,0)]
    levels={sub(t,b) for t in line for b in offsets}
    for i in range(-35,36):
        for j in range(-15,16):
            t=times(S,(i,j))
            conj=(i+j,-j)
            if compare(conj,(-20,0))>=0 and compare(conj,(20,0))<=0:
                levels.add(t)
    return sorted((t for t in levels if compare(t,h)<=0 and compare(t,neg(h))>=0),
                  key=cmp_to_key(compare))


def intersection(x,y,u,v):
    # u,v are signed distances up to the same positive scale.
    # Multiply u/(u-v) by the conjugate of its denominator.
    a,b=sub(u,v)
    m=a*a+a*b-b*b
    assert m
    t=mul(u,(a+b,-b))
    def part(p):
        e,f=mul(t,p)
        assert e%m==0 and f%m==0
        return e//m,f//m
    p,q=minus(y,x)
    return plus(x,(part(p),part(q)))


def split(cells,d,j,levels):
    @cache
    def height(z):
        return hx(d,rot(j,z))
    def upper(p):
        lo,hi=0,len(levels)
        while lo<hi:
            k=(lo+hi)//2
            if compare(levels[k],p)<=0:
                lo=k+1
            else:
                hi=k
        return lo
    out=[]
    for poly in cells:
        low=high=height(poly[0])
        for z in poly[1:]:
            h=height(z)
            if compare(h,low)<0:
                low=h
            if compare(h,high)>0:
                high=h
        idx=upper(low)
        while idx<len(levels) and compare(levels[idx],high)<0:
            t=levels[idx]
            left=[]
            right=[]
            a=poly[-1]
            u=sub(height(a),t)
            for b in poly:
                v=sub(height(b),t)
                if sign(u)*sign(v)<0:
                    z=intersection(a,b,u,v)
                    assert height(z)==t
                    left.append(z)
                    right.append(z)
                if sign(v)<=0:
                    left.append(b)
                if sign(v)>=0:
                    right.append(b)
                a,u=b,v
            assert min(len(left),len(right))>=3
            out.append(tuple(left))
            poly=right
            idx+=1
        out.append(tuple(poly))
    height.cache_clear()
    return out


def partition():
    cells=[X]
    for d in range(2):
        levels=heights(d)
        print("Grid",d,"has",len(levels),"levels per normal.",flush=True)
        for j in range(5):
            cells=split(cells,d,j,levels)
    return cells


def signs(z):
    # (x,y) of projections for each of the five pairs of opposite directions
    return [(hx(0,r),hx(1,r)) for r in (rot(j,z) for j in range(5))]


@cache
def multiples(k):
    return (times(k,CUT[0]),times(k,CUT[1]),times(k,FULL),
            tuple(signs(scale(k,v)) for v in DIR))


def legal(z,vs,c0,c1,h):
    outside=False
    for (a,b),(s,t) in zip(z,vs):
        v=add(b,t)
        if sign(sub(h,v))<0 or sign(add(h,v))<0:
            return False
        if not outside:
            u=add(a,s)
            outside=(sign(sub(c0,u))<0 or sign(add(c0,u))<0 or
                     sign(sub(c1,v))<0 or sign(add(c1,v))<0)
    return outside


def valid(poly):
    acc=O
    for p in poly:
        acc=plus(acc,p)
    z=signs(acc)
    r,t,h,V=multiples(len(poly))
    return [i for i,v in enumerate(V) if legal(z,v,r,t,h)]


@cache
def direction(a,b):
    assert a!=b
    delta=minus(b,a)
    for j in range(5):
        w=rot(j,delta)
        for d in range(2):
            if hx(d,w)==(0,0):
                return d,j
    raise ValueError("Unknown edge direction")


@cache
def coordinates(d,j,x):
    z=rot(j,x)
    return hx(d,z),hy(d,z)


def add_boundary(counts,poly,entries):
    # Sum over the orbit of the polygon under the whole dihedral group.
    # At a point with nonzero coordinates exactly one of the four choices
    # preserving the target normal line puts it in the first quadrant.
    for i,b in enumerate(poly):
        a=poly[i-1]
        assert sign(cross(minus(a,poly[i-2]),minus(b,a)))>0
        d,j=direction(a,b)
        x0,y0=coordinates(d,j,a)
        x1,y1=coordinates(d,j,b)
        assert x0==x1
        for v,k in entries:
            s,t=coordinates(d,j,v)
            x=add(x0,s)
            sx=sign(x)
            if not sx:
                continue
            if sx<0:
                x=neg(x)
            for y,amount in ((add(y0,t),k*sx),(add(y1,t),-k*sx)):
                sy=sign(y)
                if sy:
                    key=(d,x,y if sy>0 else neg(y))
                    counts[key]+=amount*sy
                    if not counts[key]:
                        del counts[key]


def verify(table):
    cells=partition()
    print("Source cells",len(cells),flush=True)
    assert len(cells)==44216
    counts=defaultdict(int)
    add_boundary(counts,P,[(O,-DEN)])
    add_boundary(counts,X,[(O,DEN)])
    low,high,n=DEN,0,0
    for poly in cells:
        row=list(map(int,next(table).split()))
        assert len(row)==20
        ids=valid(poly)
        assert ids==[i for i,x in enumerate(row) if x!=0]
        sums=[0]*5
        for i in ids:
            w=row[i]
            low=min(low,w)
            high=max(high,w)
            sums[HUE[i]]+=w
        n+=len(ids)
        assert sums==[DEN]*5
        add_boundary(counts,poly,[(DIR[i],row[i]) for i in ids])
    assert not any(s.strip() for s in table)
    print("Positive coefficients",n,"bounds",low,high,"denominator",DEN)
    assert 0<low<=high<DEN
    assert (n,low,high)==(754421,86,733174)
    print("Nonzero boundary records",len(counts))
    assert not counts
    print("Strict rational flow verified.")


if __name__=="__main__":
    with Path(__file__).with_name("weights.txt").open(encoding="ascii") as table:
        verify(table)
