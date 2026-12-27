"""Exact verification of the paths and finite residual components for (24,18)."""
from field24 import *
from pathlib import Path
from collections import defaultdict

BASE=Path(__file__).resolve().parent
SWAP = (0,13,10,18,14,22,18,23,20,1,22,6,2,7,8,0,3,14)
MOVES = (
    (11,22,1,17,18,23,20,1,2,18,21,8),
    (0,13,10,18,17,12,16,8,11,6,5,13,10,7,8,0),
    (20,9,6,14,10,18,17,1,14,22,2,18,17,1,22,19,0,8),
    (0,13,10,18,17,12,16,8,11,14,13,8,11,19))
R=128 # All vertex coordinates are multiplied by R.
Q=10**8 # Rational box coordinates have denominator Q.
W=Q//25 # Size of one bin in the spatial indices.


def action(x,i):
    return rot(bar(x) if i%2 else x, i)


def compose(i,j):
    return (i+(-1)**i*j)%24


def less(x,a,b=1):
    return sign(sub(scale(ONE,a),scale(x,b)))>0


def inside(t,r):
    return all(less(norm2(x),(r*R)**2,10**6) for x in t)


def outside(t,r):
    # A common separating half-plane, normal to the sum of the vertices.
    w=add(t[0],add(t[1],t[2]))
    s=scale(norm2(w),4*(r*R)**2)
    for x in t:
        v=dot2(x,w)
        if sign(v)<=0 or sign(sub(scale(product(v,v),10**6),s))<=0:
            return False
    return True


@lru_cache(None)
def interval(x):
    # Enclose Re(x)/R by [a/Q,(a+1)/Q].
    t=scale(x,Q)
    b=sum(map(abs,t))//R+1
    low,high=-b,b
    while high-low>1:
        mid=(low+high)//2
        if sign((t[0]-mid*R,*t[1:]))>=0:
            low=mid
        else:
            high=mid
    return low


def box(t):
    x=[interval(z) for z in t]
    y=[interval(rot(z,-6)) for z in t]
    return min(x),max(x)+1,min(y),max(y)+1


def bins(b):
    l,r,d,a=b
    for x in range(l//W,r//W+1):
        for y in range(d//W,a//W+1):
            yield x,y


def neighbors(index,b):
    for k in bins(b):
        yield from index.get(k,())


def cover(A,B):
    l,r,d,a=A
    u,v,y,z=B
    return l<=v and r>=u and d<=z and a>=y


def blank_index():
    index=defaultdict(list)
    with (BASE/'holes.txt').open() as f:
        h=int(next(f))
        assert h>0 and Q%h==0
        for row in f:
            _,_,kind,*p=map(int,row.split())
            if kind==1:
                continue
            b=tuple(u*(Q//h) for u in p)
            for j in bins(b):
                index[j].append(b)
    return index


def safe(t,i):
    b=box([canonical(z,i) for z in t])
    return all(not cover(b,v) for v in neighbors(BLANK,b))


def safe_disk(z,i):
    l,r,d,a=box((scale(canonical(z,i),R),))
    t=11*(Q//100)
    for u,v,y,x in neighbors(BLANK,(l-t,r+t,d-t,a+t)):
        if max(0,u-r,l-v)**2+max(0,y-a,d-x)**2<=t*t:
            return False
    return True


def follow(path):
    # Start in target layer 0, traversing each consecutive pair backwards and forwards.
    assert path and len(path)%2==0
    d=0
    z=ZERO
    for j in range(0,len(path),2):
        i,k=path[j:j+2]
        assert 0<=i<24 and 0<=k<24 and target_layer(i)==d
        assert source_layer(i)==source_layer(k)
        x=sub(z,U[i])
        y=add(x,U[k])
        d=target_layer(k)
        yield i,k,z,x,y,d
        z=y


def det(a):
    if not a:
        return 1
    return sum((-1)**j*b*det([r[:j]+r[j+1:] for r in a[1:]])
               for j,b in enumerate(a[0]) if b)


def check_center():
    basis=[]
    for path in (SWAP,*MOVES):
        for i,k,z,x,y,d in follow(path):
            def gt(t,r):
                return less(neg(norm2(t)),-r*r,10**6)
            def lt(t,r):
                return less(norm2(t),r*r,10**6)
            assert gt(x,766+110) and lt(x,1517-110)
            assert lt(y,758-110) or (gt(y,1610+110) and lt(y,2276-110))
            assert safe_disk(z,i) and safe_disk(y,k)
        if path==SWAP:
            assert d==1 and y==ZERO
        else:
            assert d==0 and lt(y,95)
            if not basis:
                assert gt(y,55) and lt(y,56)
            basis.extend([y,rot(y,4)])
    assert abs(det(basis))==9


def midpoint(a,b):
    p=add(a,b)
    assert all(x%2==0 for x in p)
    return tuple(x//2 for x in p)


def check_descent():
    rows={}
    bad=[]
    for line in (BASE/'descent.txt').read_text().splitlines():
        key,*edges=line.split()
        assert key not in rows and len(key)<=8
        rows[key]=None if edges==['?'] else tuple(map(int,edges))
    def visit(name,t):
        if name not in rows:
            assert len(name)<8
            a,b,c=t
            d,e,f=midpoint(a,b),midpoint(b,c),midpoint(c,a)
            for j,q in enumerate(((a,d,f),(b,e,d),(c,f,e),(d,e,f))):
                visit(name+str(j),q)
            return
        path=rows.pop(name)
        if path is None:
            assert outside(t,540)
            bad.append(t)
            return
        if not path:
            assert inside(t,90)
            return
        def move(r):
            return tuple(add(p,scale(r,R)) for p in t)
        for i,k,z,x,y,d in follow(path):
            q=move(y)
            p=move(x)
            assert outside(p,766) and inside(p,1517)
            assert inside(q,758) or (outside(q,1610) and inside(q,2276))
            assert safe(move(z),i) and safe(q,k)
        assert inside(q,540)
        assert all(less(sub(norm2(b),norm2(a)),-R*R,10000) for a,b in zip(t,q))
    count=len(rows)
    for j in range(2):
        a,b=scale(rot(B,j-1),R),scale(rot(B,j),R)
        visit('AD'[j],(ZERO,a,b))
        visit('BE'[j],(scale(a,2),scale(a,3),scale(b,3)))
        visit('CF'[j],(scale(a,2),scale(b,3),scale(b,2)))
    assert not rows
    print('total triangles',count,'residual triangles',len(bad))
    return bad


def check_finite(bad):
    # A label (g,k) stands for the g-th image of residual triangle k.
    # Include all displacements of any path using two edges between such triangles.
    # We deliberately ignore some restrictions, e.g. the position of the middle vertex.
    idx=[defaultdict(list),defaultdict(list)]
    for h in range(24):
        A=idx[target_layer(h)]
        for k,t in enumerate(bad):
            b=box([action(x,h) for x in t])
            for key in bins(b):
                A[key].append((h,k,b))
    moves=set()
    for i in range(24):
        if target_layer(i):
            continue
        for j in range(24):
            if i!=j and source_layer(i)==source_layer(j):
                moves.add((target_layer(j),sub(U[j],U[i])))
    adj=defaultdict(set)
    for n,t in enumerate(bad):
        a,b,c,d=box(t)
        for layer,delta in moves:
            l,r,u,v=box([scale(delta,R)])
            rect=(a+l,b+r,c+u,d+v)
            for h,k,q in neighbors(idx[layer],rect):
                if cover(q,rect):
                    adj[n].add((h,k,delta))
    potentials={}
    largest=0
    for j in range(24):
        for n in range(len(bad)):
            if (j,n) in potentials:
                continue
            queue=[(j,n)]
            potentials[j,n]=ZERO
            for g,a in queue:
                for h,k,delta in adj[a]:
                    key=compose(g,h),k
                    value=add(potentials[g,a],action(delta,g))
                    if key not in potentials:
                        queue.append(key)
                        potentials[key]=value
                    assert potentials[key]==value,(key,potentials[key],value)
            largest=max(largest,len(queue))
    print('residual labels',len(potentials),'largest search',largest)


if __name__=='__main__':
    check_parameters()
    BLANK=blank_index()
    check_center()
    bad=check_descent()
    check_finite(bad)
    print('central paths, descent, and finite residual components OK')
