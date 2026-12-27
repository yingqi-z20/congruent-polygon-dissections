"""At a known projective double point, match an upper bound on the Macaulay nullity."""
from pure import *
from flint import nmod_mat

from math import prod

p=1009
assert (p-1)%42==0 and all(p%i for i in range(2,33))
w=next(i for i in range(2,p) if pow(i,42,p)==1 and all(pow(i,42//l,p)!=1 for l in (2,3,7)))
def res(a):
    return (int(a.numer()(w))*pow(int(a.denom()),-1,p))%p
assert res(P)==0

def mrank(n,d,eq):
    ix={k:j for j,k in enumerate(mon(range(n),d))}
    rows=[]
    for f in eq:
        if not f:continue
        t=len(min(f))
        assert t>0 and all(len(k)==t for k in f)
        if t>d:continue
        data={key:res(a) for key,a in f.items()}
        for extra in mon(range(n),d-t):
            row=[0]*len(ix)
            for k,a in data.items():
                row[ix[tuple(sorted(k+extra))]]=a
            rows.append(row)
    return len(ix)-nmod_mat(rows,p).rank()

def val(f,v):
    return sum((c*prod((v[j] for j in k),start=O) for k,c in f.items()),Z)%P

def jac(f,v,n):
    a=[Z]*n
    for k,c in f.items():
        for h,j in enumerate(k):
            a[j]+=c*prod((v[i]for i in k[:h]+k[h+1:]),start=O)
    return [q%P for q in a]

def krank(mat):
    rows={}
    for row in mat:
        for i,r in rows.items():
            row=[(a-row[i]*b)%P for a,b in zip(row,r)]
        if not any(row):continue
        j=next(k for k,x in enumerate(row) if x)
        g=inv(row[j])
        rows[j]=[(g*a)%P for a in row]
    return len(rows)
