"""Exact verification of the paths for (24,22)."""
from field24 import *
from pathlib import Path

BASE=Path(__file__).resolve().parent
MOVES=(
    (0,(4,19,15,6,18,42,46,19,7,31,43,16)),
    (1,(0,9,13,4,8,17)),
    (5,(0,33,37,4,8,41)),
)
R=256 # All vertex coordinates are multiplied by R.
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


def follow(path):
    # From source layer 0, alternating a forward edge with a reverse edge.
    assert path and len(path)%2==0
    c=0
    z=ZERO
    for j in range(0,len(path),2):
        i,k=path[j:j+2]
        assert 0<=i<48 and 0<=k<48 and src(i)==c
        assert dst(i)==dst(k)
        y=add(z,shift(i))
        x=sub(y,shift(k))
        c=src(k)
        yield i,k,z,y,x,c
        z=x


def check_center():
    for goal,path in MOVES:
        for i,k,z,y,x,c in follow(path):
            def gt(t,r):
                return less(neg(norm2(t)),-r*r,10**6)
            def lt(t,r):
                return less(norm2(t),r*r,10**6)
            assert (gt(y,644+80) and lt(y,1483-80)) or (gt(y,2019+80) and lt(y,2846-80))
            assert lt(x,637-80) or (gt(x,1497+80) and lt(x,2001-80))
        assert c==goal
        if c:
            assert x==ZERO
        else:
            assert lt(x,10) and inverse(x)[1]==1


def midpoint(a,b):
    p=add(a,b)
    assert all(x%2==0 for x in p)
    return tuple(x//2 for x in p)


def check_descent():
    rows={}
    for line in (BASE/'descent.txt').read_text().splitlines():
        key,*edges=line.split()
        assert key not in rows and len(key)<=8
        rows[key]=tuple(map(int,edges))
    def visit(name,t):
        if name not in rows:
            assert len(name)<8
            a,b,c=t
            d,e,f=midpoint(a,b),midpoint(b,c),midpoint(c,a)
            for j,q in enumerate(((a,d,f),(b,e,d),(c,f,e),(d,e,f))):
                visit(name+str(j),q)
            return
        path=rows.pop(name)
        if not path:
            assert inside(t,43)
            return
        def move(r):
            return tuple(add(p,scale(r,R)) for p in t)

        for i,k,z,y,x,c in follow(path):
            q=move(x)
            p=move(y)
            assert (outside(p,644) and inside(p,1483)) or (outside(p,2019) and inside(p,2846))
            assert inside(q,637) or (outside(q,1497) and inside(q,2001))
        assert inside(q,400)
        assert all(less(sub(norm2(b),norm2(a)),-R*R,10000) for a,b in zip(t,q))
    count=len(rows)
    for j in range(5):
        def endpoint(h,k):
            return (scale(h,R//2) if k==0 else scale(rot(h,4),R//2) if k==5
                    else scale(rot(product(h,P),k-1),R))
        a,b=endpoint(A,j),endpoint(A,j+1)
        l,r=endpoint(B,j),endpoint(B,j+1)
        u,v=endpoint(C,j),endpoint(C,j+1)
        visit(chr(65+3*j),(ZERO,a,b))
        visit(chr(66+3*j),(l,u,v))
        visit(chr(67+3*j),(l,v,r))
    assert not rows
    print('total triangles',count)


if __name__=='__main__':
    check_parameters()
    check_center()
    check_descent()
    print('central paths and descent OK')
