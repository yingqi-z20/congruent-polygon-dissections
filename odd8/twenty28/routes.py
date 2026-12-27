"""正二十边形的 28 等分，核验路径及其短步生成元。"""
from field import *
from itertools import permutations
from pathlib import Path
from collections import Counter
S=256

def inside(points,r,outside=False):
    bound=mul(S,r)
    if outside:
        return any(all(sign(sub(proj(rot(j,z)),bound))>=0 for z in points)
                   for j in range(20))
    return all(sign(sub(proj(rot(j,z)),bound))<=0 for z in points for j in range(20))

def ball_legal(z,layer):
    # cos(π/20)>10/11，扰动半径至多 1/10 时投影改变小于 11/100。
    assert sign(sub(mul(121,(2,1,0,0)),mul(400,ONE)))>0
    H=[mul(100,proj(rot(j,z))) for j in range(20)]
    margin=mul(11*SCALE,ONE)
    def inner(r):
        return all(sign(sub(sub(mul(100,r),margin),x))>0 for x in H)
    def outer(r):
        return any(sign(sub(x,add(mul(100,r),margin)))>0 for x in H)
    if layer>=5:
        return inner(B) or (inner(D) and outer(A))
    return inner(A) and outer(B)

def walk(path,triangle=None,source=5,end=5):
    assert len(path)%2==0
    z=ZERO
    layer=source
    scale=1 if triangle is None else S
    for i in path:
        assert 0<=i<40
        a=(i-(i//20)*K)%5
        b=5+i//20
        if layer>=5:
            assert layer==b
            layer=a
            z=sub(z,mul(scale,DIRECTIONS[i]))
        else:
            assert layer==a
            layer=b
            z=add(z,mul(scale,DIRECTIONS[i]))
        if triangle is None:
            assert ball_legal(z,layer)
        else:
            t=[add(p,z) for p in triangle]
            if layer>=5:
                assert inside(t,B) or (inside(t,D) and inside(t,A,True))
            else:
                assert inside(t,A) and inside(t,B,True)
    assert layer==end
    return z

def midpoint(x,y):
    p=add(x,y)
    assert all(t%2==0 for t in p)
    return tuple(t//2 for t in p)

def determinant(a):
    ans=0
    for s in permutations(range(4)):
        x=(-1)**sum(s[i]>s[j] for i in range(4) for j in range(i+1,4))
        for i,j in enumerate(s):
            x*=a[i][j]
        ans+=x
    return ans

def verify():
    assert ball_legal(ZERO,5)
    assert walk((0,22,21,19,2,29,30,3,11,33),end=6)==ZERO
    z=walk((0,10,9,19,9,21,20,8))
    assert all(t%SCALE==0 for t in z)
    z=tuple(t//SCALE for t in z)
    n=norm2(z)
    assert sign(sub(ONE,mul(32**2,n)))>0
    assert determinant([times(n,tuple(int(i==j)for j in range(4)))for i in range(4)])==1
    print('短步已核验，系数为',z)
    rows=iter((Path(__file__).parent/'descent.txt').read_text().splitlines())
    cnt=Counter()
    r2=mul((SCALE*S)**2,ONE)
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
            assert all(sign(sub(r2,mul(100,norm2(p))))>=0 for p in t)
            return
        z=walk(w,t,layer,layer if not w else 5+w[-1]//20)
        for p in t:
            d=sub(norm2(p),norm2(add(p,z)))
            assert sign(sub(mul(10**6,d),r2))>0
    def left(r):return mul(S,of_real(r))
    def mid(r):return mul(S//2,r+r)
    for t in ((ZERO,left(B),mid(B)),(left(A),left(D),mid(D)),(left(A),mid(D),mid(A))):
        for layer in (5,6):
            rec(t,layer)
    assert next(rows,None) is None
    print('目标层下降已核验，按路径长度计数',sorted(cnt.items()))

if __name__=='__main__':
    verify()
