"""正十八边形 21 等分的路径证书。运算在 Z[2cos(π/9)] 内进行。"""
from pathlib import Path
from collections import Counter
from verify import (SCALE,F,ONE,ZERO,R,DIRECTIONS,rot,add,sub,mul,times,of_real,
                    proj,sign,norm2)

def source(i):
    return 2*(i//18)+i%2

def target(i):
    return 4+i%3

def inside(points,r,outside=False):
    # 每个点必须在同一侧的要求在 outside 时通过同一条支撑直线实现。
    bound=mul(r,R)
    if outside:
        return any(all(sign(sub(proj(rot(j,z)),bound))>=0 for z in points)
                   for j in range(18))
    return all(sign(sub(proj(rot(j,z)),bound))<=0 for z in points for j in range(18))

def ball_legal(z,layer):
    # |w|<=R/4 蕴含 |proj(w)|<=27R/100，因为 cos(π/18)>25/27。
    # cos²(π/18)=(2+u)/4。
    assert sign(sub(mul(27**2,(2,1,0)),mul(4*25**2,ONE)))>0
    h=[mul(100,proj(rot(j,z))) for j in range(18)]
    def inner(r):
        return all(sign(sub(mul(100*r-27,R),x))>0 for x in h)
    def outer(r):
        return any(sign(sub(x,mul(100*r+27,R)))>0 for x in h)
    if layer<4:
        return inner(5) and outer(2)
    return inner(2) or (inner(7) and outer(5))

def walk(layer,path,triangle=None):
    assert layer>=4 and len(path)%2==0
    z=ZERO
    scale=1 if triangle is None else 8
    for i in path:
        assert 0<=i<36
        if layer<4:
            assert source(i)==layer
            layer=target(i)
            z=add(z,mul(scale,DIRECTIONS[i]))
        else:
            assert target(i)==layer
            layer=source(i)
            z=sub(z,mul(scale,DIRECTIONS[i]))
        if triangle is None:
            assert ball_legal(z,layer)
        else:
            t=[add(p,z) for p in triangle]
            if layer<4:
                assert inside(t,5*scale) and inside(t,2*scale,True)
            else:
                assert inside(t,2*scale) or (inside(t,7*scale) and inside(t,5*scale,True))
    assert layer>=4
    return layer,z

def midpoint(x,y):
    p=add(x,y)
    assert all(t%2==0 for t in p)
    return tuple(t//2 for t in p)

def verify():
    assert walk(4,(0,4,28,32))==(6,ZERO)
    lam=(2,-1,0)
    delta=of_real(times(R,lam))
    assert walk(4,(0,14,29,31,13,11,29,23,2,8,29,23,8,12))==(4,rot(-6,delta))
    assert sign(lam)>0 and sign(sub(ONE,mul(8,lam)))>0
    print('中心换层与短步已核验')
    # 36 不是 16 的倍数，递归细分时再统一放大 8 倍。
    rows=iter((Path(__file__).parent/'descent.txt').read_text().splitlines())
    cnt=Counter()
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
        r2=times(mul(8,R),mul(8,R))
        if m==0:
            assert all(sign(sub(r2,mul(16,norm2(p))))>=0 for p in t)
            return
        _,z=walk(layer,w,t)
        for p in t:
            d=sub(norm2(p),norm2(add(p,z)))
            assert sign(sub(mul(10000,d),r2))>0
    a=mul(8,of_real(R))
    b=mul(4,R+R)
    for t in ((ZERO,mul(2,a),mul(2,b)),(mul(5,a),mul(7,a),mul(7,b)),(mul(5,a),mul(7,b),mul(5,b))):
        for layer in range(4,7):
            rec(t,layer)
    assert next(rows,None) is None
    print('目标层下降已核验，按路径长度计数',sorted(cnt.items()))

if __name__=='__main__':
    verify()
