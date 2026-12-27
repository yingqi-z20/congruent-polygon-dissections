"""Finite verifier for finite.md, part 1. Python 3.10+, standard library.
Pipe stdout to the executable built from finite_certificate.cpp.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import gcd
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def partitions(n, top=7):
    if n==0:
        yield ()
    for i in range(1,min(n,top)+1):
        for r in partitions(n-i,i):
            yield (i,)+r

def mass_bound():
    found=Counter()
    for b in partitions(7):
        if len(b)<3:
            continue
        if not any(abs(sum(r*v for r,v in zip(e,b)))==1
                   for e in product((-1,1),repeat=len(b))):
            continue
        for blocks in product(*(list(partitions(a)) for a in b)):
            if not any(len(u)>1 for u in blocks) or max(map(len,blocks))>3:
                continue
            K=sum(z*z for u in blocks for z in u)
            if K<=7:
                continue
            s=len(b)
            assert s<=5
            if s>=4:
                assert K<=13
            if s==3 and b[0]==4:
                continue
            twice=3*K-sum(z*z for z in b)
            assert twice%2==0
            found[s]=max(found[s],twice//2)
    assert found=={3:14,4:12,5:8}

# Fraction-free determinant after repeatedly multiplying the values for
# opposite roots of unity. A singular circulant has determinant zero.
def det(word,n):
    y=[0]*n
    for i in word:
        y[i]+=1
    while n%2==0:
        h=n//2
        z=[0]*h
        for i in range(h):
            for j in range(h):
                z[(i+j)%h]+=y[2*i]*y[2*j]
                z[(i+j+1)%h]-=y[2*i+1]*y[2*j+1]
        n=h
        y=z
    a=[[y[(i-j)%n] for j in range(n)] for i in range(n)]
    den=1
    for k in range(n):
        t=next((i for i in range(k,n) if a[i][k]),None)
        if t is None:
            return 0
        a[k],a[t]=a[t],a[k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                q=a[i][j]*a[k][k]-a[i][k]*a[k][j]
                assert q%den==0
                a[i][j]=q//den
        den=a[k][k]
    return abs(den)

# Extended Euclidean algorithm over the rationals. Exact checking of
# the returned inverse makes the intermediate normalization immaterial.
def inverse_denominator(word,d):
    def clean(a):
        while a and not a[-1]:
            a.pop()
        return a
    r=[-1]+[0]*(d-1)+[1]
    t=[0]*d
    for x in word:
        t[x]+=1
    clean(t)
    u=[0]*d
    v=[1]+[0]*(d-1)
    while len(t)>1:
        while len(r)>=len(t):
            m=len(r)-len(t)
            c,z=r[-1],t[-1]
            r=clean([z*x for x in r[:m]]+[z*x-c*y for x,y in zip(r[m:],t)])
            u=[z*u[j]-c*v[(j-m)%d] for j in range(d)]
            g=gcd(*r,*u)
            if g>1:
                r=[x//g for x in r]
                u=[x//g for x in u]
        r,t=t,r
        u,v=v,u
    if not t:
        assert det(word,d)==0
        return 0
    assert [sum(v[(i-a)%d] for a in word) for i in range(d)]==[t[0]]+[0]*(d-1)
    return abs(t[0])//gcd(t[0],*v)

def basic_words(d):
    # An affine change of indices reduces the number of representatives.
    # The orientation multiplicities are listed with repetitions.
    seen=set()
    units=[x for x in range(d) if gcd(x,d)==1]
    for a in combinations_with_replacement(range(0,d,2),3):
        for b in combinations_with_replacement(range(1,d,2),3):
            y=tuple(sorted((0,)+a+b))
            if gcd(d,*y)!=1 or len(set(y))>5 or y in seen:
                continue
            for j in set(y):
                if j%2==0:
                    for k in units:
                        seen.add(tuple(sorted(k*(t-j)%d for t in y)))
            yield y

def lifts(word,d):
    c=Counter(word)
    for choices in product(*(combinations_with_replacement(range(3),n) for n in c.values())):
        if not any(len(set(v))>1 for v in choices):
            continue
        yield tuple(x+d*k for x,v in zip(c,choices) for k in v)

def small_cases():
    few={}
    rows=[]
    for d in range(4,17,2):
        n=y=z=0
        few[d]=6
        for b in basic_words(d):
            n+=1
            q=inverse_denominator(b,d)
            if not q or 392%q:
                continue
            y+=1
            if q%2:
                few[d]=min(few[d],len(set(b)))
            L=7 if q%2 else 14
            for w in lifts(b,d):
                K=sum(x*x for x in Counter(w).values())
                if K<=L:
                    continue
                z+=1
                t=det(w,3*d)
                assert not t or t%L**(3*d//2)
        rows.append((d,n,y,z))
    print("Small cycles (d, tested, smooth inverse denominator, lifts):",rows,file=sys.stderr)
    return few

@lru_cache(None)
def allowed_order(e,s):
    if e<=2:
        return True
    assert e%7
    H={0,1}
    x=7%e
    while x!=1:
        H.add(x)
        x=x*7%e
    # Searching any subset of the progressions gives an upper bound.
    for a in (0,1):
        for z in H:
            h=z-a
            if 2*h%e and all((a+i*h)%e in H for i in range(2,s)):
                return False
    return True

def cap(d,s):
    n=d
    while n%7==0:
        n//=7
    m=1 if n==d else s-1
    return m*sum(1+(j%2==0) for j in range(n) if allowed_order(n//gcd(n,j),s))

def size_bound(s,K,b,c):
    assert K**1000 < 7**(1500-b)
    assert 2**(s-2)*c**(s-1)>=1000**(s-1)
    m=(2*(1000+c))**(s-1)//(s*b**(s-1))
    assert s*m>2*4**(s-1)
    return m

def jobs():
    mass_bound()
    few=small_cases()
    assert size_bound(3,14,143,708)==190
    # Job 0 uses all support sizes up to five, with odd denominator.
    forbidden=(18,20,22,26,28,32,34,38,42,46,58,62,74,86)
    work=[(0,d) for d in forbidden]
    work.extend((3,d) for d in range(18,393,2))
    for s,K,b,c in ((4,12,223,630),(5,8,431,595)):
        m=size_bound(s,K,b,c)
        survivors=[]
        for d in range(18,m+1,2):
            if any(d%a==0 for a in forbidden):
                continue
            if any(d%a==0 and few[a]>s for a in few):
                continue
            if 1000*cap(d,s)<=b*d:
                continue
            survivors.append(d)
            work.append((s,d))
        print("Support",s,"bound",m,"remaining cycles",survivors,file=sys.stderr)
    assert Counter(x for x,y in work)=={0:14,3:188,4:16,5:20}
    return work

if __name__=="__main__":
    for s,d in jobs():
        print(s,d)
