import sys
sys.path.insert(0,'result/reflect')
from quintet import *
def dr(sign):
    A=[scl(z,s)for s in (1,-1)for z in ROOTS]
    order=[j+5*(x<0)for j,x in enumerate(sign)]
    T=[(ZERO,)*3,(ONE,ZERO,ZERO),(ZERO,ONE,sub(ROOTS[1],ROOTS[4])),(ZERO,ONE,sub(ROOTS[4],ROOTS[1])),(ONE,ZERO,ZERO)]
    def mul_idx(i,j):return (i+j)%5+5*((i//5)^(j//5))
    choices=[[(mul_idx(i,j),scale(t,A[i]))for j,t in zip(order,T)]for i in range(10)]
    d=Counter()
    def visit(i,used,c,v):
        if i==10:
            d[v]+=c
            return
        for j,w in choices[i]:
            if not(used>>j&1):
                visit(i+1,used|(1<<j),c*(-1)**((used>>(j+1)).bit_count()&1),tuple(add(x,y)for x,y in zip(v,w)))
    visit(0,0,1,(ZERO,)*3)
    return {a:b for a,b in d.items()if b}
def sig(V):return tuple(sigma(a,4)for a in V)
def cross(V,W):
    return tuple(sub(mul(V[(i+1)%3],W[(i+2)%3]),mul(V[(i+2)%3],W[(i+1)%3]))for i in range(3))
def real(V):
    if not any(x!=ZERO for x in V):return True
    w=V[pivot(V)]
    return all(mul(x,sigma(w,4))==mul(w,sigma(x,4))for x in V)
def split(P):
    planes={};lines={}
    x=max(P,key=lambda k:abs(P[k]))
    for y in P:
        if P[x]*P[y]>=0:continue
        r=minus(x,y)
        if real(r):
            h=normalized(r)
            planes[h]=1
        else:
            h=normalized(cross(r,sig(r)))
            lines[h]=1
    return planes,lines
if __name__=='__main__':
    for sign in ((-1,1,1,1,1),(1,-1,1,1,-1)):
        P=dr(sign)
        A,B=split(P)
        print(len(P),max(map(abs,P.values())),len(A),len(B),flush=True)
from math import lcm
def clear(V):
    q=lcm(*(x.denominator for v in V for x in v))
    return tuple(tuple(int(x*q) for x in v)for v in V)
@lru_cache(None)
def times(a,b):return mul(a,b)
def test(P,L):
    v=clear(L)
    d=Counter()
    for a,c in P.items():
        d[add(add(times(a[0],v[0]),times(a[1],v[1])),times(a[2],v[2]))]+=c
    return all(x==0 for x in d.values())
def check(P,A,B):
    planes=[]
    out=set(B)
    for v in A:
        V=clear(v)
        j=pivot(V)
        h=V[j]
        d=Counter()
        for a,c in P.items():
            z=tuple(sub(times(x,h),times(y,a[j]))for x,y in zip(a,V))
            d[z]+=c
        Q={x:y for x,y in d.items()if y}
        if not Q:
            planes.append(v)
        else:
            x=max(Q,key=lambda x:abs(Q[x]))
            for y in Q:
                if Q[x]*Q[y]>=0:continue
                w=cross(V,minus(x,y))
                if real(w):out.add(normalized(w))
    print(len(planes),len(out),flush=True)
    good={v for v in out if test(P,v)}
    return planes,good
if __name__=='__main__':
 for sign in ((-1,1,1,1,1),(1,-1,1,1,-1)):
    P=dr(sign)
    A,B=split(P)
    U,V=check(P,A,B)
    print('survive',len(U),len(V),flush=True)
    for v in U+list(V):print(clear(v))
