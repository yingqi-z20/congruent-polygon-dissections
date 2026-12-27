"""正十八边形 15 等分的路径。全程用整数在三次域内运算。"""
from pathlib import Path
from collections import Counter
from verify import (A,B,C,D,ONE,ZERO,R,DIRECTIONS,rot,add,sub,mul,times,of_real,
                    proj,sign,norm2)
S=64

def inside(points,r,outside=False):
    bound=mul(S,r)
    if outside:
        return any(all(sign(sub(proj(rot(j,z)),bound))>=0 for z in points)
                   for j in range(18))
    return all(sign(sub(proj(rot(j,z)),bound))<=0 for z in points for j in range(18))

def ball_legal(z,layer):
    assert sign(sub(mul(27**2,(2,1,0)),mul(4*25**2,ONE)))>0
    h=[mul(100,proj(rot(j,z))) for j in range(18)]
    def inner(r):
        return all(sign(sub(sub(mul(100,r),mul(27,R)),x))>0 for x in h)
    def outer(r):
        return any(sign(sub(x,add(mul(100,r),mul(27,R))))>0 for x in h)
    if layer<3:
        return inner(A) or (inner(C) and outer(B))
    return (inner(B) and outer(A)) or (inner(D) and outer(C))

def walk(layer,path,triangle=None):
    assert layer<3 and len(path)%2==0
    z=ZERO
    scale=1 if triangle is None else S
    for i in path:
        assert 0<=i<18
        if layer<3:
            assert i%3==layer
            layer=3+i%2
            z=add(z,mul(scale,DIRECTIONS[i]))
        else:
            assert 3+i%2==layer
            layer=i%3
            z=sub(z,mul(scale,DIRECTIONS[i]))
        if triangle is None:
            assert ball_legal(z,layer)
        else:
            t=[add(p,z) for p in triangle]
            if layer<3:
                assert inside(t,A) or (inside(t,C) and inside(t,B,True))
            else:
                assert ((inside(t,B) and inside(t,A,True))
                         or (inside(t,D) and inside(t,C,True)))
    assert layer<3
    return layer,z

def midpoint(x,y):
    p=add(x,y)
    assert all(t%2==0 for t in p)
    return tuple(t//2 for t in p)

def verify():
    assert ball_legal(ZERO,0)
    assert walk(0,(0,2,17,3,6,14))==(2,ZERO)
    lam=(2,-1,0)
    delta=of_real(times(R,lam))
    assert walk(0,(0,8,17,1,7,11,17,1,10,6,0,16,7,17))==(2,delta)
    assert sign(lam)>0 and sign(sub(ONE,mul(8,lam)))>0
    print('中心换层与短步已核验')
    rows=iter((Path(__file__).parent/'descent.txt').read_text().splitlines())
    cnt=Counter()
    r2=times(mul(S,R),mul(S,R))
    def rec(t,layer):
        m,*w=map(int,next(rows).split())
        if m==-1:
            assert not w
            x,y,z=t
            a,b,c=midpoint(x,y),midpoint(x,z),midpoint(y,z)
            for s in ((x,a,b),(a,y,c),(b,c,z),(a,c,b)):
                rec(s,layer)
            return
        assert m==len(w)
        cnt[m]+=1
        if m==0:
            assert all(sign(sub(r2,mul(16,norm2(p))))>=0 for p in t)
            return
        _,z=walk(layer,w,t)
        for p in t:
            d=sub(norm2(p),norm2(add(p,z)))
            assert sign(sub(mul(10000,d),r2))>0
    def left(r):return mul(S,of_real(r))
    def mid(r):return mul(S//2,r+r)
    for t in ((ZERO,left(A),mid(A)),(left(B),left(C),mid(C)),(left(B),mid(C),mid(B))):
        for layer in range(3):
            rec(t,layer)
    assert next(rows,None) is None
    print('源层下降已核验，按路径长度计数',sorted(cnt.items()))

if __name__=='__main__':
    verify()
