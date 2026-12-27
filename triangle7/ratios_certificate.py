"""Rational input generator for the paired-ratio interval certificate."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import ceil, factorial, floor, gcd
from functools import lru_cache
import sys

S=10**6
tol=Q(1,10**15)
pi0=Q(314159265358979323846,10**20)


def atan(x):
    s=sum(Q((-1)**j,(2*j+1)*x**(2*j+1)) for j in range(30))
    return s,s+Q(1,61*x**61)


@lru_cache(None)
def trig(n,k):
    x=pi0*((k+6*n)%(12*n)-6*n)/(6*n)
    return tuple(sum((-1)**(j//2)*x**j/factorial(j) for j in range(i,31,2))
                 for i in (0,1))


def shrink(t):
    return (1 if t>0 else -1)*int(S*max(0,abs(t)-tol))


def angle(n,j):
    x=12*j%(4*n)
    return min(x,4*n-x)


def ratios(n):
    assert 8<=n<=64 and n%2==0 and n%3!=0
    for j,k in combinations_with_replacement(range(1,n//2,2),2):
        if gcd(j,k,n)!=1:continue
        x,y=sorted([angle(n,j),angle(n,k)])
        assert x>0 and x%2==y%2==0
        def rad(z):
            c=trig(n,z)[0]-tol
            assert c>0
            return S/(2*c)
        r=rad(2*n-y//2)
        R=ceil(r)
        D=ceil(max(Q(1732051,10**6)*r,r+rad(y//2)))
        cut=ceil(rad(2))
        c,s=trig(n,2*n-x)
        A=floor(2*(c-tol)*S)
        B=ceil(2*(s+tol)*S)
        height=S-floor(S*S/A)
        side=S-floor(rad(2*n-x//2)*trig(n,x//2)[0])
        print(n,j,k,A,B,R,D,cut,height,side)
        for h in range(6*n):print(*map(shrink,trig(n,2*h)))


if __name__=='__main__':
    assert sys.flags.optimize==0
    a,b=atan(5);c,d=atan(239)
    assert pi0<16*a-4*d<16*b-4*c<pi0+Q(1,10**20)
    assert (pi0+Q(1,10**20))**31/factorial(31)+Q(1,10**20)<tol
    assert 2*(1+2*S*tol)**2<4 and 1732051**2>3*10**12
    for n in (list(map(int,sys.argv[1:])) or [8,10,14]):ratios(n)
    print(0)
