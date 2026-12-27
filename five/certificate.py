"""Certify generic cubic Macaulay rank at all primitive roots of allowed orders."""
from blocks import *
from flint import nmod_mat,nmod_poly,fmpz_poly
from math import gcd,prod,isqrt
from collections import defaultdict

p=1009
assert all(p%d for d in range(2,isqrt(p)+1))
E=next(k for k in range(p)if (k*k-k+1)%p==0)
A=sp.symbols('A')

rays=[
    [2,2/r,2-e,(1+e)/r,e,(1-e)/r],
    [2,2/r,e,(1-e)/r,1-e,e/r],
    [3,3*e,2*e-1,2-e,0,0],
    [1,-e/r,-e,1/r,0,0],
    *[[1,e**2/r,1+e,(2-e)*e**2/r,2*e*t,2*(1-e)*e**2/r*t] for t in (0,1)],
    *[[1,e**2/r,e-1,-e*e**2/r,2*e*t,2*(1-e)*e**2/r*t] for t in (0,1)]]
tangent={
    2:[0,0,1,1,0,0],
    3:[0,1/r,1,0,0,0],
    4:[0,e-1,r,e,0,0],
    6:[0,1/r,1,0,0,0],
}

def coefficients(data):
    for label,expr in data.items():
        a,b=order(expr)
        if isinstance(label,tuple):
            assert b-a<=(4 if label[0]!=label[1] else 6)
        else:assert a==b==0
        for i in range(a,b+1):
            f=expr.coeff(z,i)
            if f:yield f

def check_points(j,fs):
    vals={u:norm(sp.sympify(t)) for u,t in zip(vs,rays[j])}
    tangent_j=tangent.get(j)
    if tangent_j:
        assert tangent_j[0]==0 and (1 in tangent_j or e in tangent_j)
    for expr in fs:
        assert norm(expr.xreplace(vals))==0
        if tangent_j:
            assert norm(sum(expr.diff(u).xreplace(vals)*v for u,v in zip(vs,tangent_j)))==0

def row(f):
    # After removal of a unit power of r, return a row over F_p[r].
    lo,hi=order(f,r)
    obj=sp.Poly(sp.expand(f*r**(-lo)),*vs,r,e)
    slots=defaultdict(lambda:[0]*(hi-lo+1))
    for t,a in obj.terms():
        k=tuple(i for i,j in enumerate(t[:-2])for _ in range(j))
        slots[k][t[-2]]+=int(a.p)*pow(int(a.q),-1,p)*E**t[-1]
    assert len(set(map(len,slots)))==1
    return hi-lo,{k:nmod_poly([x%p for x in val],p) for k,val in slots.items()}

def mac(fs,d=3):
    cwr=combinations_with_replacement
    ix={v:i for i,v in enumerate(cwr(range(6),d))}
    rows=[]
    zero=nmod_poly([],p)
    for f in fs:
        deg,co=row(f)
        for m in cwr(range(6),d-len(next(iter(co)))):
            a=[zero]*len(ix)
            for k,v in co.items():
                a[ix[tuple(sorted(k+m))]]=v
            rows.append((deg,a))
    return sorted(rows,key=lambda x:x[0])

def pivots(B):
    R,k=B.rref()
    ids=[next(j for j in range(R.ncols()) if R[i,j]!=0)for i in range(k)]
    assert len(set(ids))==k
    return ids
def determinant(H,rank,pt=11):
    B=nmod_mat([[a(pt)for a in row]for _,row in H],p)
    ids=pivots(B.transpose())[:rank]
    assert len(ids)==rank,(len(ids),rank)
    ix=pivots(nmod_mat([[B[i,j]for j in range(B.ncols())]for i in ids],p))
    assert len(ix)==rank
    square=[[H[i][1][j] for j in ix] for i in ids]
    D=sum(H[i][0] for i in ids)
    assert D<p
    F=nmod_poly([],p)
    U=nmod_poly([1],p)
    for x in range(D+1):
        val=nmod_mat([[a(x)for a in row]for row in square],p).det()
        F+=U*((val-F(x))/U(x))
        assert F(x)==val
        U*=nmod_poly([-x,1],p)
    assert F.degree()>=0
    return F,D

def divisible(F):
    D=F.degree()
    # phi(n)^2 >= n/2.
    N=2*D**2
    phis=list(range(N+1))
    for i in range(2,N+1):
        if phis[i]!=i:continue
        for j in range(i,N+1,i):phis[j]-=phis[j]//i
    for n in range(7,N+1):
        if phis[n]>D or gcd(n,6)!=1:continue
        q=nmod_poly([int(x)%p for x in fmpz_poly.cyclotomic(n)],p)
        assert q.degree()==phis[n]
        if (F%q).degree()<0:yield n

def certify(j,C):
    fs=list(coefficients(C))
    check_points(j,fs)
    H=mac(fs)
    dim=2 if j in tangent else 1
    D=56-dim
    F,deg=determinant(H,D)
    bad=list(divisible(F))
    print(j,len(fs),len(H),D,deg,F.degree(),bad,flush=True)
    assert not bad

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    for j in range(8):
        certify(j,dict(Block(j).items()))
