"""Checks in projected.md for the non-centred case. Requires python-flint."""
import math
import sys
from pathlib import Path
from itertools import combinations
from collections import Counter

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
SOURCE=HERE.parent/'triangle_more'/'result'/'finite7'
sys.path.insert(0,str(SOURCE))
import field as F
from actual_certificate import K,W,S,R,real_imag,sign,dif,prod

def rank(E,V,m):
    M=F.f.fmpq_poly(F.f.fmpz_poly.cyclotomic(m))
    z=F.f.fmpq_poly([0,1])
    D=math.lcm(*(int(v.denom()) for v in V))
    for p,g in ((65537,3),(1000000007,5)):
        assert F.f.fmpz(p).is_prime()
        A=[[0]*(m+m//3) for _ in range(m)]
        for h in range(m):
            for e,v in zip(E,V):
                k=(e+h)%m
                x=(D*v*z**k)%M
                assert x.denom()==1
                t=sum(int(c)*103**i for i,c in enumerate(x.coeffs()))
                A[h][k]+=pow(g,t,p)
            A[h][m+h%(m//3)]=1
        if F.f.nmod_mat(A,p).rank()==m:return True
    return False

def vertices(ineq):
    # Bounded polygon with h*x+k*y <= q.
    for (a,b,c),(r,s,t) in combinations(ineq,2):
        D=dif(prod(a,s),prod(b,r))
        if not sign(D):continue
        A=dif(prod(c,s),prod(b,t))
        B=dif(prod(a,t),prod(c,r))
        if sign(D)<0:A,B,D=(dif((0,0),v)for v in (A,B,D))
        if all(sign(dif(dif(prod(q,D),prod(h,A)),prod(k,B)))>=0
               for h,k,q in ineq):
            yield A,B,D

def bounded(U,T,z):
    A,B,D=z
    P=[]
    for u,t in zip(U,T):
        for c in (K(1),W,S):
            r,i=real_imag(c*u)
            a,b=real_imag(c*t)
            # -2 Re(c*u*point) <= 1 + 2 Re(c*t*z).
            P.append((prod(dif((0,0),r),D),prod(i,D),
                      dif(dif(D,prod(b,B)),prod(dif((0,0),a),A))))
    for h,k,l in vertices(P):
        # 2/5 <= Re(point) <= 1 and |Im(point)| <= 2/15.
        assert sign(dif(prod((5,0),h),prod((2,0),l)))>=0
        assert sign(dif(l,h))>=0
        for t in (15,-15):
            assert sign(dif(prod((2,0),l),prod((t,0),k)))>=0

def area(E,V,m):
    assert m==12
    count=0
    d=math.lcm(*(int(v.denom()) for v in V))
    for k in (1,7):
        # All field embeddings fixing omega.
        U=[R**(k*e%12) for e in E]
        T=[sum((int(x*d)*R**((l*k)%12)for l,x in enumerate(v.coeffs())),K())*u
           for u,v in zip(U,V)]
        assert T[0].degree()==-1 and T[2]
        for o in range(7):
            ineq=[]
            for j,p in ((0,K(1)),(o,S)):
                for h,u in enumerate(U):
                    g=u*U[j]**11
                    for c in (K(1),W,S):
                        re,im=real_imag(c*(T[h]-g*T[j]))
                        rhs=real_imag(c*g*p)[0]
                        ineq.append((dif((0,0),re),im,(1+rhs[0],rhs[1])))
            Z=list(vertices(ineq))
            if not Z:continue
            A,B,D=Z[0]
            for h,l,t in Z:
                assert prod(h,D)==prod(A,t) and prod(l,D)==prod(B,t)
            bounded(U,T,Z[0])
            count+=1
    return count

def verify():
    C=Counter()
    for line in (SOURCE/'types.txt').read_text().splitlines():
        q,_,*U=map(int,line.split())
        if F.setK(q,U[:7],U[7:]):continue
        m=F.M.m
        for l in (F.M.n,m-F.M.n):
            for a in range(1,min(8,2*l%m)):
                j=(l-a)%m
                if j%6==0:assert F.M.A[(j-1)%m]
        for tpl in F.solve():
            V=F.vals(tpl)
            if not F.valid(V):continue
            if rank(F.M.E,V,m):
                C[(m,'full')]+=1
            else:
                C[(m,'bound')]+=1
                C[(m,'points')]+=area(F.M.E,V,m)
    assert C==Counter({(12,'full'):28,(24,'full'):2,(42,'full'):4,
                       (12,'bound'):8,(12,'points'):8})
    print(sorted(C.items()))

if __name__=='__main__':
    assert __debug__
    verify()
