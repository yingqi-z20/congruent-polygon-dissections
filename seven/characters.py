"""Exact search for singular character orders when two angles differ by a seventh root."""
from functools import cache
from math import gcd


@cache
def phi(n):
    return sum(gcd(i,n)==1 for i in range(n))


@cache
def modulus(n):
    t = 32**n-1
    for d in range(1,n):
        if n%d==0:
            t,r = divmod(t,modulus(d))
            assert r==0
    return t


def possible(n,r):
    M = modulus(n)
    z = [pow(32,i,M) for i in range(n)]
    c = [(z[i]+z[-i])%M for i in range(n)]
    a,b,d = set(),set(),set()
    for i in range(n):
        target = gcd(i,r,n)
        k = 1+c[r]+c[i]+c[i-r]
        for j in range(n):
            if gcd(target,j)!=1:
                continue
            if (k+2+c[j]+c[j-r]+c[j-i])%M==0:
                a.add((i,j))
            if (k-c[j])%M==0:
                b.add((i,j))
            if (1+c[i]+c[j]+c[j-i]-c[r])%M==0:
                d.add((i,j))
    return a,b,d


def enum():
    opts = [[],[],[]]
    for n in range(1,841):
        if not any((210*h)%n==0 for h in range(1,5)):
            continue
        for r in ([0,n//7] if n%7==0 else [0]):
            for case,qs in enumerate(possible(n,r)):
                if qs:
                    opts[case].append((n,r,sorted(qs)))
    return opts


if __name__=='__main__':
    for k,t in enumerate(enum()):
        print("case",k,[(n,r,len(q)) for n,r,q in t],
              "N <=",sum(phi(n) for n in {v[0] for v in t}))
        for n,r,q in t:print(n,r,q[:10])
