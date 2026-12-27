"""正十四边形 18 等分的路径证书核验。"""
from pathlib import Path
from collections import Counter
from verify import (A,B,C,D,AA,BB,CC,ONE,ZERO,R,DIRECTIONS,rot,add,sub,mul,
                    times,of_real,proj,sign,norm2,tip,K)
S=4096

def inside(points,h,r,outside=False):
    # 在同一投影轴上，凹口多边形的两个截距 h 和 r 分别限制
    # 第一大、第二大的绝对投影。
    hi=mul(S,h)
    lo=mul(S,r)
    if outside:
        unique=0
        for j in range(7):
            z=[proj(rot(j,p)) for p in points]
            if any(all(sign(sub(mul(t,v),hi))>=0 for v in z) for t in (-1,1)):
                return True
            if any(all(sign(sub(mul(t,v),lo))>=0 for v in z) for t in (-1,1)):
                unique+=1
        return unique>=2
    count=0
    for j in range(7):
        z=[proj(rot(j,p)) for p in points]
        if any(sign(sub(hi,v))<0 or sign(add(hi,v))<0 for v in z):
            return False
        if any(sign(sub(lo,v))<0 or sign(add(lo,v))<0 for v in z):
            count+=1
    return count<=1

def ball_legal(z,layer):
    assert sign(sub(mul(16**2,(2,1,0)),mul(4*15**2,ONE)))>0
    t=mul(16,R)
    vals=[mul(100,proj(rot(j,z))) for j in range(7)]
    if layer<7:
        h=sub(mul(100,A),t)
        r=sub(mul(100,AA),t)
        assert all(sign(sub(h,v))>0 and sign(add(h,v))>0 for v in vals)
        return sum(sign(sub(r,v))<=0 or sign(add(r,v))<=0 for v in vals)<=1
    r=sub(mul(100,BB),t)
    h=add(mul(100,A),t)
    return (all(sign(sub(r,v))>0 and sign(add(r,v))>0 for v in vals)
            and any(sign(sub(v,h))>0 or sign(add(v,h))<0 for v in vals))

def walk(layer,path,triangle=None):
    assert layer<7 and len(path)%2==0
    z=ZERO
    scale=1 if triangle is None else S
    for i in path:
        assert 0<=i<28
        source=(i-K*(i//14))%7
        target=7+i//14
        if layer<7:
            assert source==layer
            layer=target
            z=add(z,mul(scale,DIRECTIONS[i]))
        else:
            assert target==layer
            layer=source
            z=sub(z,mul(scale,DIRECTIONS[i]))
        if triangle is None:
            assert ball_legal(z,layer)
        else:
            t=[add(p,z) for p in triangle]
            if layer<7:
                assert inside(t,A,AA) or (inside(t,C,CC) and inside(t,B,BB,True))
            else:
                assert ((inside(t,B,BB) and inside(t,A,AA,True))
                         or (inside(t,D,D) and inside(t,C,CC,True)))
    assert layer<7
    return layer,z

def midpoint(x,y):
    p=add(x,y)
    assert all(t%2==0 for t in p)
    return tuple(t//2 for t in p)

def verify():
    assert ball_legal(ZERO,0)
    assert walk(0,(0,13,6,5,21,20,27,26))==(3,ZERO)
    lam=(-5,1,1)
    delta=rot(-4,of_real(times(R,lam)))
    assert walk(0,(0,1,8,10,3,5,12,13))==(6,delta)
    assert sign(lam)>0 and sign(sub(ONE,mul(20,lam)))>0
    assert times(lam,(-3,4,5))==ONE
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
            assert all(sign(sub(mul(9,r2),mul(400,norm2(p))))>=0 for p in t)
            return
        _,z=walk(layer,w,t)
        for p in t:
            d=sub(norm2(p),norm2(add(p,z)))
            assert sign(sub(mul(10000,d),r2))>0
    def left(r):return mul(S,of_real(r))
    def mid(r):return mul(S//2,r+r)
    ta,tb,tc=mul(S,tip(A,AA)),mul(S,tip(B,BB)),mul(S,tip(C,CC))
    for t in ((ZERO,left(AA),ta),(ZERO,ta,mid(A)),(left(BB),left(B),tb),
              (left(B),left(CC),mid(CC)),(left(B),mid(CC),mid(B)),
              (left(CC),tc,mid(C)),(left(CC),mid(C),mid(CC))):
        for layer in range(7):
            rec(t,layer)
    assert next(rows,None) is None
    print('源层下降已核验，按路径长度计数',sorted(cnt.items()))

if __name__=='__main__':
    verify()
