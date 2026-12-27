"""Exact verification of the paths for (20,18)."""
from field20 import *
from pathlib import Path

BASE=Path(__file__).resolve().parent
MOVES=(
    (0,(0,38,23,9,14,18,8,4,14,32)),
    (1,(0,8,30,38)),
)
R=4096 # All vertex coordinates are multiplied by R.


def less(x,a,b=1):
    return sign(sub(scale(ONE,a),scale(x,b)))>0


def inside(t,r):
    return all(less(norm2(x),(r*R)**2,10**6) for x in t)


def insideQ(t,h):
    return all(less(rot(x,k),h*R,1000) for x in t for k in range(20))


def outsideQ(t,h):
    return any(all(less(neg(rot(x,k)),-h*R,1000) for x in t) for k in range(20))


def interior(t,source,margin=0):
    if source:
        return (insideQ(t,975-margin)
                or (outsideQ(t,1818+margin) and insideQ(t,2520-margin)))
    return ((outsideQ(t,976+margin) and insideQ(t,1817-margin))
            or (outsideQ(t,2521+margin) and insideQ(t,3000-margin)))


def follow(path):
    # From source layer 0, alternating a forward edge with a reverse edge.
    assert path and len(path)%2==0
    c=0
    z=ZERO
    for j in range(0,len(path),2):
        i,k=path[j:j+2]
        assert 0<=i<40 and 0<=k<40 and src(i)==c
        assert dst(i)==dst(k)
        y=add(z,shift(i))
        x=sub(y,shift(k))
        c=src(k)
        yield i,k,z,y,x,c
        z=x


def check_center():
    for goal,path in MOVES:
        for i,k,z,y,x,c in follow(path):
            assert interior((scale(y,R),),False,22)
            assert interior((scale(x,R),),True,22)
        assert c==goal
        if c:
            assert x==ZERO
        else:
            assert less(norm2(x),7*7,10**6) and inverse(x)[1]==1


def midpoint(a,b):
    p=add(a,b)
    assert all(x%2==0 for x in p)
    return tuple(x//2 for x in p)


def check_descent():
    rows={}
    for line in (BASE/'descent.txt').read_text().splitlines():
        key,*edges=line.split()
        assert key not in rows and len(key)<=12
        rows[key]=tuple(map(int,edges))
    def visit(name,t):
        if name not in rows:
            assert len(name)<12
            a,b,c=t
            d,e,f=midpoint(a,b),midpoint(b,c),midpoint(c,a)
            for j,q in enumerate(((a,d,f),(b,e,d),(c,f,e),(d,e,f))):
                visit(name+str(j),q)
            return
        path=rows.pop(name)
        if not path:
            assert inside(t,21)
            return
        def move(r):
            return tuple(add(p,scale(r,R)) for p in t)

        for i,k,z,y,x,c in follow(path):
            q=move(x)
            p=move(y)
            assert interior(p,False) and interior(q,True)
        assert inside(q,750)
        assert all(less(sub(norm2(b),norm2(a)),-R*R,10**6) for a,b in zip(t,q))
    count=len(rows)
    for j in range(3):
        def endpoint(h,k):
            if not k:
                return scale(rot(h,1),R//2)
            return scale(rot(product(h,P),k),R)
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
