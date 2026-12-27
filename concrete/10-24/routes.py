"""Certify small moves, change of layer, and a uniform inward path. Standard library only."""
from pathlib import Path

if not __debug__:
    raise RuntimeError("Verification requires assertions. Remove -O and unset PYTHONOPTIMIZE.")
from field import (O,CORNER,BORDER,DIRECTIONS,HUE,sub,plus,minus,scale,mirror,
                   rot,times,mul,hx,norm,sign,cross)


def checked_path(path,inside,ring,directions=DIRECTIONS):
    assert len(path)%2==0
    delta=O
    g=0
    for j,i in enumerate(path):
        assert 0<=i<20
        if j%2==0:
            assert HUE[i]==g
            delta=plus(delta,directions[i])
            assert ring(delta)
        else:
            delta=minus(delta,directions[i])
            g=HUE[i]
            assert inside(delta)
    return delta,g


def center():
    # The disk of radius 17/20 changes the two projections by at most
    # 17/10 and 9/10, respectively. Check the latter squared.
    # 4 cos^2(18 deg) = 2+f.
    assert sign(sub(times(81,(2,1)),(289,0)))>0
    safety=(17,9)
    def inner(x):
        return all(sign(sub(times(10,sub(BORDER[d],hx(d,rot(j,x)))),(safety[d],0)))>0
                   for d in range(2) for j in range(10))
    def ring(x):
        return (all(sign(sub((111,0),times(10,hx(1,rot(j,x)))))>0 for j in range(10))
                and any(sign(sub(times(10,sub(hx(d,rot(j,x)),BORDER[d])),(safety[d],0)))>0
                        for d in range(2) for j in range(10)))
    assert inner(O)
    switch=[0,11,16,4,9,11,16,5,0,1,15,4,9,11,7,10,15,4,18,6]
    move=[0,11,16,4,13,2,7,19,14,2,7,18,13,1,15,3]
    assert checked_path(switch,inner,ring)==(O,1)
    assert checked_path(move,inner,ring)==(rot(7,((2,-1),(0,0))),3)
    assert mul((2,-1),(1,1))==(1,0)
    assert sign(sub((4,0),times(10,(2,-1))))>0


def test_triangle(tri,path):
    border=tuple(times(8,h) for h in BORDER)
    a,b,c=tri
    assert sign(cross(minus(b,a),minus(c,a)))>0
    if not path:
        assert all(sign(sub((289*64,0),times(400,norm(x))))>0 for x in tri)
        return
    def inner(delta):
        return all(sign(sub(border[d],hx(d,rot(j,plus(x,delta)))))>=0
                   for d in range(2) for j in range(10) for x in tri)
    def ring(delta):
        y=[plus(x,delta) for x in tri]
        return (all(sign(sub((12*8,0),hx(1,rot(j,x))))>=0 for j in range(10) for x in y)
                and any(all(sign(sub(hx(d,rot(j,x)),border[d]))>=0 for x in y)
                        for d in range(2) for j in range(10)))
    assert inner(O)
    delta,g=checked_path(path,inner,ring,tuple(scale(8,v) for v in DIRECTIONS))
    for x in tri:
        drop=sub(norm(x),norm(plus(x,delta)))
        assert sign(sub(times(1000,drop),(64,0)))>0


def mid(x,y):
    z=plus(x,y)
    assert all(t%2==0 for p in z for t in p)
    return tuple(tuple(t//2 for t in p) for p in z)


def main():
    # Coordinates below are uniformly multiplied by 8.
    center()
    print("Local motions verified.")
    leaves={}
    for s in Path(__file__).with_name("descent.txt").read_text().splitlines():
        key,*path=s.split()
        assert key not in leaves
        leaves[key]=list(map(int,path))
    total=len(leaves)
    longest=max(map(len,leaves.values()))
    def visit(tri,key):
        if key in leaves:
            test_triangle(tri,leaves.pop(key))
        else:
            assert len(key)<4
            a,b,c=tri
            e,f,g=mid(a,b),mid(b,c),mid(c,a)
            for i,t in enumerate(((a,e,g),(b,f,e),(c,g,f),(e,f,g))):
                visit(t,key+str(i))
    h=scale(8,CORNER)
    for i in range(5):
        visit((O,rot(i,mirror(h)),rot(i,h)),str(2*i))
        visit((O,rot(i,h),rot(i+1,mirror(h))),str(2*i+1))
    assert not leaves
    print("Inward paths verified on",total,"triangles, maximum",longest,"edges.")


if __name__=="__main__":
    main()
