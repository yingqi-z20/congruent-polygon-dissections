"""正二十边形的 25 等分，核验路径及其短步生成元。"""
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
    # cos(π/20)>3/4，扰动半径至多 3/40 时投影改变小于 1/10。
    assert sign(sub(mul(16,(2,1,0,0)),mul(4*9,ONE)))>0
    H=[mul(10,proj(rot(j,z))) for j in range(20)]
    margin=mul(SCALE,ONE)
    def inner(r):
        return all(sign(sub(sub(mul(10,r),margin),x))>0 for x in H)
    def outer(r):
        return any(sign(sub(x,add(mul(10,r),margin)))>0 for x in H)
    if layer==4:
        return inner(B) or (inner(D) and outer(A))
    return inner(A) and outer(B)

def walk(path,triangle=None):
    assert len(path)%2==0
    z=ZERO
    layer=4
    scale=1 if triangle is None else S
    for i in path:
        assert 0<=i<20
        if layer==4:
            layer=i%4
            z=sub(z,mul(scale,DIRECTIONS[i]))
        else:
            assert i%4==layer
            layer=4
            z=add(z,mul(scale,DIRECTIONS[i]))
        if triangle is None:
            assert ball_legal(z,layer)
        else:
            t=[add(p,z) for p in triangle]
            if layer==4:
                assert inside(t,B) or (inside(t,D) and inside(t,A,True))
            else:
                assert inside(t,A) and inside(t,B,True)
    assert layer==4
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
    assert ball_legal(ZERO,4)
    z=walk((0,8,7,19,9,5,16,12,3,19,0,8,9,1))
    assert all(t%SCALE==0 for t in z)
    z=tuple(t//SCALE for t in z)
    n=norm2(z)
    assert sign(sub(ONE,mul(25**2,n)))>0
    assert determinant([times(n,tuple(int(i==j)for j in range(4)))for i in range(4)])==25
    print('短步已核验，系数为',z)
    rows=iter((Path(__file__).parent/'descent.txt').read_text().splitlines())
    cnt=Counter()
    r2=mul((SCALE*S)**2,ONE)
    def rec(t):
        m,*w=map(int,next(rows).split())
        if m==-1:
            assert not w
            x,y,z=t
            a,b,c=midpoint(x,y),midpoint(x,z),midpoint(y,z)
            for s in ((x,a,b),(a,y,c),(b,c,z),(a,c,b)):
                rec(s)
            return
        assert m==len(w)
        cnt[m]+=1
        if m==0:
            assert all(sign(sub(mul(9,r2),mul(1600,norm2(p))))>=0 for p in t)
            return
        z=walk(w,t)
        for p in t:
            d=sub(norm2(p),norm2(add(p,z)))
            assert sign(sub(mul(10**6,d),r2))>0
    def left(r):return mul(S,of_real(r))
    def mid(r):return mul(S//2,r+r)
    for t in ((ZERO,left(B),mid(B)),(left(A),left(D),mid(D)),(left(A),mid(D),mid(A))):
        rec(t)
    assert next(rows,None) is None
    print('目标层下降已核验，按路径长度计数',sorted(cnt.items()))

if __name__=='__main__':
    verify()
