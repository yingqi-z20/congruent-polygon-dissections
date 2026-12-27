"""正九边形 30 等分的下降、原地换层、单位生成步核验。"""
from pathlib import Path
from field import *


def path(edges, src, tgt):
    layer, x = 0, ZERO
    assert len(edges)%2==0
    for i,j in zip(edges[::2],edges[1::2]):
        assert 0<=i<36 and 0<=j<36
        assert i%2==layer and HUE[i]==HUE[j]
        x = sub(x,STEPS[i])
        src(x)
        layer = j%2
        x = add(x,STEPS[j])
        tgt(x,layer)
    return x,layer


# Squared length of the scale factor.
L2 = mul(LENGTH,LENGTH)


def central():
    # 2 Re varies by at most 9/5 on a disc of radius 9/10.
    def fits(x,bound):
        return sg(minus(times(5,minus(bound,x)),times(9,LENGTH)))>0

    def src(x):
        h = [height(j,x) for j in range(18)]
        assert all(fits(a,TA) for a in h)
        assert any(fits(TB,a) for a in h)

    def tgt(y,layer):
        h = [height(j,y) for j in range(18)]
        assert all(fits(times(-1,T),h[j]) for j in range(layer,18,2))
        assert all(fits(x,TB) for x in h) or any(fits(TA,x) for x in h)

    assert fits(O,TB)
    assert path([0,22,18,5,13,23],src,tgt)==(ZERO,1)
    u = V
    for _ in range(3):
        u = sub(u,rot(1,u))
    assert path([0,28,8,18,10,20,0,28],src,tgt)==(rot(17,u),0)
    assert sg(minus(L2,times(16,norm(u))))>0
    h = height(4,ONE)
    assert sg(h)>0 and sg(minus(E,times(2,h)))>0


def descent():
    rows = [s.strip().split() for s in
            Path(__file__).with_name("descent.txt").read_text().splitlines()]
    words = {a:list(map(int,b)) for a,*b in rows}
    assert len(rows)==len(words)==20
    s = 4
    def midpoint(a,b):
        p = add(a,b)
        assert all(v%2 == 0 for v in p)
        return tuple(v//2 for v in p)
    def visit(code,tri):
        if code not in words:
            assert len(code)<3
            a,b,c = tri
            e,f,h = midpoint(a,b),midpoint(b,c),midpoint(c,a)
            for i,subtri in enumerate(((a,e,h),(b,f,e),(c,h,f),(e,f,h))):
                visit(code+str(i),subtri)
            return
        edges = words.pop(code)
        if not edges:
            for x in tri:
                assert sg(minus(times(81*s*s,L2),times(100,norm(x))))>0
            return
        assert len(edges)<=4
        def grid(x):
            return [[height(j,add(p,scale(s,x))) for p in tri] for j in range(18)]
        def le(t,h):
            return sg(minus(t,times(s,h)))<=0
        def ge(t,h):
            return sg(minus(t,times(s,h)))>=0
        def src(x):
            hs = grid(x)
            assert all(le(t,TA) for row in hs for t in row)
            assert any(all(ge(t,TB) for t in row) for row in hs)

        def tgt(y,layer):
            hs = grid(y)
            assert all(ge(t,times(-1,T)) for row in hs[layer::2] for t in row)
            assert (all(le(t,TB) for row in hs for t in row)
                    or any(all(ge(t,TA) for t in row) for row in hs))
        delta,_ = path(edges,src,tgt)
        for x in tri:
            d = minus(norm(x),norm(add(x,scale(s,delta))))
            assert sg(minus(times(1000,d), times(s*s,L2)))>0

    tris = [(ZERO,B+O,tip(B)), (ZERO,tip(B),rot(1,B+O)),
            (A+O,OUTER,tip(A)), (OUTER,MID,tip(A)), (MID,rot(1,A+O),tip(A))]
    for i,t in enumerate(tris):
        visit(str(i),tuple(scale(s,p) for p in t))
    assert not words


if __name__ == "__main__":
    central()
    descent()
    print("OK 20 descent triangles, layer switch and unit step.")
