"""精确核验三条中心路径和 24 个三角形的下降。"""
from pathlib import Path
from field24 import *


def path(edges,srcok,dstok):
    x,t = ZERO,0
    assert len(edges)%2==0
    for i,j in zip(edges[::2],edges[1::2]):
        assert 0<=i<48 and 0<=j<48
        assert i%3==t and src(i)==src(j)
        x = sub(x,DIRECTIONS[i])
        srcok(x)
        x,t = add(x,DIRECTIONS[j]),j%3
        dstok(x)
    return x,t


def conjugate(x,k):
    y = ZERO
    for j,v in enumerate(x):
        y = add(y,scale(U[j*k%24],v))
    return y


def core():
    # 2R' Re(x/R') with |R'|=1. A projection margin for radius 9/50
    # means its squared modulus is at least (18*SCALE/50)^2.
    def margin(x):
        return sign(x)>0 and sign(sub(scale(norm2(x),2500),scale(ONE,(18*SCALE)**2)))>0
    def region(x):
        h = tuple(proj(rot(x,j)) for j in range(24))
        def inside(k):
            return all(margin(sub(scale(H,k),v)) for v in h)
        def outside(k):
            return any(margin(sub(v,scale(H,k))) for v in h)
        return inside,outside
    def srcok(x):
        lo,hi = region(x)
        assert lo(5) and hi(2)
    def dstok(x):
        lo,hi = region(x)
        assert lo(2) or (lo(7) and hi(5))
    dstok(ZERO)
    assert path([0,31,7,23,44,36,6,25],srcok,dstok)==(ZERO,1)
    assert path([24,5,35,43,22,6,30,23],srcok,dstok)==(ZERO,2)
    a,t = path([0,31,7,15,36,5,35,0,21,13],srcok,dstok)
    assert t==1 and all(v%SCALE==0 for v in a)
    u = tuple(v//SCALE for v in a)
    check = ONE
    for k in (1,5,7,11,13,17,19,23):
        check = product(check,conjugate(u,k))
    assert check==ONE and sign(sub(scale(ONE,49),scale(norm2(u),10000)))>0
    print("two switches and a unit step:",u)


def descent():
    rows = [s.split() for s in Path(__file__).with_name("descent.txt").read_text().splitlines()]
    tree = {a:list(map(int,b)) for a,*b in rows}
    assert len(tree)==len(rows)==24
    m = 2**max(len(code.split(".")[1]) for code in tree)
    def half(a,b):
        x = add(a,b)
        assert all(v%2==0 for v in x)
        return tuple(v//2 for v in x)
    def visit(code,tri):
        if code not in tree:
            assert len(code.split(".")[1])<5
            a,b,c = tri
            e,f,h = half(a,b),half(b,c),half(c,a)
            for i,t in enumerate(((a,e,h),(b,f,e),(c,h,f),(e,f,h))):
                visit(code+str(i),t)
            return
        word = tree.pop(code)
        if not word:
            for x in tri:
                assert sign(sub(scale(ONE,81*(SCALE*m)**2),scale(norm2(x),2500)))>0
            return
        assert len(word)<=6
        def test(x):
            hs = [tuple(proj(rot(add(p,scale(x,m)),j)) for p in tri) for j in range(24)]
            def inside(k):
                return all(sign(sub(scale(H,k*m),v))>=0 for row in hs for v in row)
            def outside(k):
                return any(all(sign(sub(v,scale(H,k*m)))>=0 for v in row) for row in hs)
            return inside,outside
        def srcok(x):
            lo,hi = test(x)
            assert lo(5) and hi(2)
        def dstok(x):
            lo,hi = test(x)
            assert lo(2) or (lo(7) and hi(5))
        shift,_ = path(word,srcok,dstok)
        for x in tri:
            d = sub(norm2(x),norm2(add(x,scale(shift,m))))
            assert sign(sub(scale(d,1000),scale(ONE,(m*SCALE)**2)))>0
    index = 0
    for j in (0,1):
        x = lambda k: point(j,k)
        y = lambda k: midpoint(1,k) if j else point(1,k)
        for tri in ((ZERO,x(2),y(2)),(x(5),x(7),y(7)),(x(5),y(7),y(5))):
            visit(str(index)+".",tuple(scale(p,m) for p in tri))
            index += 1
    assert not tree
    print("OK 24 descent triangles.")


if __name__=="__main__":
    core()
    descent()
