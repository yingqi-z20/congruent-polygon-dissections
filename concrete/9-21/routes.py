"""正九边形 21 等分，核验中心盘的三条路径及整片下降。"""
from pathlib import Path
from field import *


def layer(i):
    return i%2 + 2*(i>=18)


def path(edges,src,tgt):
    current,x = 0,ZERO
    assert len(edges)%2==0
    for i,j in zip(edges[::2],edges[1::2]):
        assert 0<=i<36 and 0<=j<36
        assert layer(i)==current and HUE[i]==HUE[j]
        x = sub(x,STEPS[i])
        src(x)
        current = layer(j)
        x = add(x,STEPS[j])
        tgt(x,current%2)
    return x,current


L2 = mul(LENGTH,LENGTH)


def legal(hs,radius,source,parity=0):
    def below(h):
        return all(sg(minus(h,x))>=0 for row in hs for x in row)
    def above(h):
        return any(all(sg(minus(x,h))>=0 for x in row) for row in hs)
    def region(r):
        return times(radius,r)
    if source:
        return ((below(region(TA)) and above(region(TH)))
                or (below(region(TC)) and above(region(TB))))
    if not all(sg(plus(x,region(T)))>=0 for row in hs[parity::2] for x in row):
        return False
    return above(region(TA)) or below(region(TB)) or (above(region(TC)) and below(region(TH)))


def central():
    # At scale 5, the radius 1/5 contributes 2 to the doubled projections.
    def hs(x):
        return [[plus(times(5,height(j,x)),times(k,LENGTH)) for k in (-2,2)]
                for j in range(18)]
    def src(x):
        assert legal(hs(x),5,True)
    def tgt(y,parity):
        assert legal(hs(y),5,False,parity)
    tgt(ZERO,0)
    assert path([0,28,18,11,1,29],src,tgt)==(ZERO,3)
    x,b = path([0,28,30,2,8,18,24,14,16,26],src,tgt)
    assert b==2 and sg(minus(times(49,L2),times(10000,norm(x))))>0
    u = scale(18,ONE)
    for _ in range(3):
        u = sub(u,rot(1,u))
    assert path([0,28,26,16,10,20,34,6,0,28,26,16],src,tgt)==(rot(7,u),0)
    assert sg(minus(L2,times(400,norm(u))))>0


def descent():
    rows = [s.strip().split() for s in
            Path(__file__).with_name("descent.txt").read_text().splitlines()]
    words = {a:list(map(int,b)) for a,*b in rows}
    assert len(rows)==len(words)==78
    s = 2**max(len(code.split(".")[1]) for code in words)
    def midpoint(a,b):
        p = add(a,b)
        assert all(v%2 == 0 for v in p)
        return tuple(v//2 for v in p)
    def visit(code,tri):
        if code not in words:
            assert len(code.split(".")[1])<7
            a,b,c = tri
            e,f,h = midpoint(a,b),midpoint(b,c),midpoint(c,a)
            for i,subtri in enumerate(((a,e,h),(b,f,e),(c,h,f),(e,f,h))):
                visit(code+str(i),subtri)
            return
        edges = words.pop(code)
        if not edges:
            for x in tri:
                assert sg(minus(times(169*s*s,L2),times(10000,norm(x))))>0
            return
        assert len(edges)<=10
        def grid(x):
            return [[height(j,add(p,scale(s,x))) for p in tri] for j in range(18)]
        def src(x):
            assert legal(grid(x),s,True)
        def tgt(y,parity):
            assert legal(grid(y),s,False,parity)
        delta,_ = path(edges,src,tgt)
        for x in tri:
            d = minus(norm(x),norm(add(x,scale(s,delta))))
            assert sg(minus(times(10000,d),times(s*s,L2)))>0

    mid = by(times(9,D),add(ONE,rot(2,ONE)))
    tris = [(ZERO,B+O,tip(B)), (ZERO,tip(B),rot(1,B+O)),
            (A+O,OUTER,tip(A)), (OUTER,mid,tip(A)), (mid,rot(1,A+O),tip(A)),
            (C+O,H+O,tip(H)),(C+O,tip(H),tip(C)),
            (tip(C),tip(H),rot(1,H+O)), (tip(C),rot(1,H+O),rot(1,C+O))]
    def reflect(p):
        return rot(2,bar(p))
    rest = [(reflect(b),reflect(a),reflect(c)) for a,b,c in tris]
    for i,t in enumerate(tris+rest):
        visit(f"{i}.",tuple(scale(s,p) for p in t))
    assert not words


if __name__=="__main__":
    central()
    descent()
    print("OK 78 descent triangles, two layer transfers and a generating step.")
