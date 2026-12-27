from characters import phi, possible
from math import gcd
from itertools import product
from functools import cache


@cache
def roots(e,r):
    return possible(e,r%e)


def angles(m):
    r=m//7
    div=[d for d in range(1,m+1) if m%d==0]
    for case in range(3):
        ns=[]
        for x,y in product(range(m),repeat=2):
            if gcd(m,r,x,y)!=1:continue
            sing=[e for e in div if (x%e,y%e) in roots(e,r)[case]]
            N=sum(phi(e) for e in sing)
            if 3*N<2*phi(m):continue
            ns.append((x,y,N,sing))
        yield case,ns


# If phi(7d)<=42 with 7∤d, then phi(d)<=7. Every prime factor of d is <=7
# and the exponents satisfy p^(e-1)(p-1)<=7. If 7 divides d, d=7 or 14.
def small():
    for a,b,c in product(range(4),range(3),range(2)):
        d=2**a*3**b*5**c
        if phi(d)<=7:yield 7*d
    yield 49
    yield 98

if __name__=='__main__':
 for m in sorted(small()):
    for case,ns in angles(m):
        if ns:print(m,case,len(ns),ns[:12])
