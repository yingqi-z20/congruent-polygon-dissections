"""Verifies the angular sieve in paired.md and supplies integer rotation bounds."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement
from math import gcd, factorial
import sys
import flint

@lru_cache(None)
def units(m):
    return [i for i in range(m) if gcd(i,m)==1]

@lru_cache(None)
def cyclic(m,p):
    return flint.nmod_poly([-1]+[0]*(m-1)+[1],p)

def defect(m,A,p):
    X=[0]*m
    for a in A:X[a]+=1
    return flint.nmod_poly(X,p).gcd(cyclic(m,p)).degree()

@lru_cache(None)
def residues(q,B):
    Y=[0]*q
    Y[0]=3
    for b in B:Y[b]+=1
    F=flint.fmpz_poly(Y)
    E=abs(F.resultant(flint.fmpz_poly([-1]+[0]*(q//2-1)+[1])))
    O=abs(F.resultant(flint.fmpz_poly([1]+[0]*(q//2-1)+[1])))
    if not E*O:return None
    return [ (int(p),p!=2 and O%p==0) for p,k in (E*O).factor()
             if p!=3 and p<2**62 and p.is_prime() ]

def pairs(m,N):
    def canonical(k):
        i=k%N
        return min(i,N-i)
    for v,w in combinations_with_replacement(range(1,N//2+1,2),2):
        if gcd(N,v,w)!=1:continue
        V=sorted((v,w))
        if any(sorted((canonical(k*v),canonical(k*w)))<V for k in units(m)):continue
        yield v*m//N,w*m//N

def views(m,v,w):
    # Conjugate by a unit of Z/m, then allow each pair to be
    # reversed, and allow exchanging the two pairs.
    H=[]
    for k in units(m):
        for swap in (False,True):
            a,b=(k*w%m,k*v%m) if swap else (k*v%m,k*w%m)
            if a not in (v,m-v) or b not in (w,m-w):continue
            for i in range(2):
                for j in range(2):
                    if (-1)**i*a%m==v and (-1)**j*b%m==w:
                        H.append((k,swap,i*a,j*b))
    for x in range(m):
        for y in range(m):
            if gcd(x,y,v,w,m//3)!=1:continue
            good=True
            for k,swap,i,j in H:
                a,b=(y,x) if swap else (x,y)
                if ((k*a+i)%m, (k*b+j)%m) < (x,y):
                    good=False
                    break
            if good:yield x,y

def sieve(q):
    m=3*q
    f=len(units(m))
    C=Counter()
    remaining=[]
    P=flint.fmpz_poly([-1]+[0]*(m-1)+[1])
    for N in range(8,q+1,2):
        if q%N or N%3==0:continue
        for v,w in pairs(m,N):
            for x,y in views(m,v,w):
                A=(0,q,2*q,x,(x+v)%m,y,(y+w)%m)
                C['profiles']+=1
                if 2*defect(m,A,7)<f:continue
                C['7']+=1
                M=flint.fmpz_poly([A.count(i)for i in range(m)])
                if M.gcd(P).degree()!=2*q//N:continue
                C['zeros']+=1
                primes=residues(q,tuple(sorted(i%q for i in A[3:])))
                if primes is None:continue
                if any(defect(m,A,p)<(f if odd else f//2)for p,odd in primes):continue
                C['final']+=1
                remaining.append((x,y,v,w,N))
    print(q,*(C[s] for s in ('profiles','7','zeros','final')),file=sys.stderr)
    assert remaining==([(1,10,3,3,14),(5,20,3,3,14),(6,33,3,3,14),(15,24,3,3,14)]
                       if q==14 else [])

S=10**7
pi0=Q(314159265358979323846,10**20)
tol=Q(1,10**15)

def atan(x):
    s=sum(Q((-1)**j,(2*j+1)*x**(2*j+1))for j in range(30))
    return s,s+Q(1,61*x**61)

@lru_cache(None)
def trig(j):
    x=pi0*((j+42)%84-42)/42
    return tuple(sum((-1)**(k//2)*x**k/factorial(k)for k in range(h,31,2))
                 for h in (0,1))

def table():
    a,b=atan(5);c,d=atan(239)
    assert pi0<16*a-4*d<16*b-4*c<pi0+Q(1,10**20)
    assert (pi0+Q(1,10**20))**31/factorial(31)+Q(1,10**20)<tol
    def shrink(t):
        return (1 if t>0 else -1)*int(S*max(0,abs(t)-tol))
    assert 2*(1+2*S*tol)**2<4
    for j in range(42):print(*map(shrink,trig(2*j)))
    def radius(k):
        c=trig(k)[0]-tol
        assert c>0
        return S/(2*c)
    assert radius(1)<5020000
    for h,A,B,R,D in [(6,1652,1127,7360000,12740000),
                      (10,1911,590,6400000,11770000),
                      (2,1246,1564,8880000,15380000)]:
        c,s=trig(14-h)
        assert A<=2000*(c-tol) and B>=2000*(s+tol)
        r=radius(14-h//2)
        assert r<R and 3*r*r<D*D and r+radius(h//2)<D
        print(A,B,R,D)

if __name__=='__main__':
    assert sys.flags.optimize==0
    if sys.argv[1:]==[]:
        for q in range(8,64,2):sieve(q)
    else:assert sys.argv[1:]==['--table-only']
    table()
