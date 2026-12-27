"""Saturation and terminal checks in power.md.

The C++ enumerator emits each remaining modular vector. This script
uses integer arithmetic over Z[r] and Q, with Python 3.10+ only.
"""
import sys
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations
from math import gcd
from pole_certificate import (PROFILES, POWERS, allterms, close, residual,
                              lin, coords, mul, sub, plus)

assert __debug__

def roots(q):
    a,m = 3,7
    while m<q:
        while (a*a-a+1)%(7*m):
            a+=m
        m*=7
    return a,1-a

def image(v,n,q,r,s):
    a = b = 0
    for i in range(6):
        x,y = v[2*i:2*i+2]
        a+=(x+r*y)*n[i]
        b+=(x+s*y)*n[6+i]
    return a%q,b%q

@lru_cache(None)
def sets(i):
    # Differences in D and P_0. The latter includes both source parities.
    p = PROFILES[i]
    first = [[v for v,w,k in allterms(i)[j]] for j in (6,0)]
    extra = []
    for d in (1,2,3):
        H = Counter()
        def rec(h,mask,v,c):
            if h==6:
                H[v]+=c
                return
            for j in range(8):
                col = 6+h%2 if j==7 else (h+p[j])%6
                if col in (0,d) or mask>>col&1:
                    continue
                w = list(v)
                if j>=2:
                    w[2*j-4]+=POWERS[h][0]
                    w[2*j-3]+=POWERS[h][1]
                k = -c if (mask>>col).bit_count()%2 else c
                rec(h+1,mask|1<<col,tuple(w),k)
        rec(0,0,(0,)*12,1)
        extra.append([v for v,k in H.items() if k])
    return first+extra

def basis(rows,r):
    M = {}
    use = []
    has_c = False
    for v in rows:
        w = [(a+r*b)%7 for a,b in zip(v[::2],v[1::2])]
        has_c |= bool(w[-1])
        for j in range(6):
            k = w[j]
            if not k:
                continue
            if j not in M:
                M[j] = [x*pow(k,-1,7)%7 for x in w]
                use.append(v)
                break
            w = [(x-k*y)%7 for x,y in zip(w,M[j])]
    assert len(use)==5 and has_c
    return use

def det5(M,cols):
    z = (0,0)
    for s in permutations(cols):
        inv = sum(x>y for j,x in enumerate(s) for y in s[j+1:])
        u = ((-1)**inv,0)
        for v,j in zip(M,s):
            u = mul(u,v[2*j:2*j+2])
        z = plus(z,u)
    return z

def saturation(i,n):
    q = 343
    r,s = roots(q)
    rows = {(1,0)*5+(-7,0)}
    for j,T in enumerate(sets(i)):
        init = {}
        for v in T:
            a = image(v,n,q,r,s)
            if a in init:
                rows.add(sub(v,init[a]))
            else:
                init[a] = v
        if j==1:
            M = basis(rows,3)
            basis(rows,5)
    z = []
    for j in range(6):
        d = det5(M,[k for k in range(6) if k!=j])
        z.append(tuple((-1)**j*x for x in d))
    assert any(u!=(0,0) for u in z)
    for v in rows:
        a = b = 0
        for j,(x,y) in enumerate(z):
            c,d = mul((x,y),v[2*j:2*j+2])
            a+=c
            b+=d
        assert (a,b)==(0,0)

def cells(i,n,q):
    r,s = roots(q)
    G = []
    m = q//7
    for T in allterms(i):
        H = defaultdict(list)
        for v,w,e in T:
            H[image(v,n,q,r,s)].append((w,e))
        # Not even one complete horizontal seven-point line at any
        # relative scale. Thus each residue must cancel separately.
        for k in range(1,7):
            counts = Counter((a%m,b%m,(a//m-k*(b//m))%7) for a,b in H)
            assert max(counts.values())<7
        for z in H.values():
            assert sum(e for w,e in z)==0
            G.append(tuple(z))
    return tuple(sorted(G,key=len))

def special(i,n,q):
    a,b = n[:6],n[6:]
    u,v = roots(q)
    if any(x[0] or x[5] for x in (a,b)):
        return ''
    if all(x[1]==x[2]==0 and x[3] and (x[3]+x[4])%q==0 for x in (a,b)):
        return 'one'
    if all(x[3]==x[4]==0 and x[1] and (x[1]+x[2])%q==0 for x in (a,b)):
        return 'one'
    if i==0 and all(x[1] and x[1]==x[2] and x[3]==x[4]==q-x[1]
                    for x in (a,b)):
        return 'paired'
    if all(x[1] and x[2]==q-x[1] and x[3]==x[1]*pow(r,2*i,q)%q
           and x[4]==q-x[3] for x,r in ((a,u),(b,v))):
        return 'columns'
    return ''

def check(i,G,case):
    done,A = close(i,G)
    if done:
        return 'quadratic'
    if case=='one':
        return case
    if case=='paired':
        C = lin((3,1),(6,1),(5,-1),(4,-1))
        assert all(A.contains(v) for v in coords(C))
        return case
    if case=='columns':
        assert all(A.contains(v) for v in coords(lin((2,1))))
        return case
    return residual(i,'',G,A)

def main():
    good = False
    low = set()
    high = set()
    for line in sys.stdin:
        assert not good
        if line.strip()=='complete':
            good = True
            continue
        op,i,q,s,*v = line.split()
        i,q,s = int(i),int(q),int(s)
        n = tuple(map(int,v))
        assert i in (0,1) and len(n)==12 and all(0<=a<q for a in n)
        assert gcd(q,*n)==1
        if op=='S':
            assert q==343 and s==0
            low.add((i,n))
        else:
            assert op=='P' and q in (49,343,2401) and s in (1,3)
            high.add((i,q,n))
    assert good
    assert len(low)==81 and len(high)==84
    for i,n in sorted(low):
        saturation(i,n)
    print('Saturation checked',len(low),flush=True)
    K = Counter()
    seen = {}
    for i,q,n in sorted(high):
        G = cells(i,n,q)
        case = special(i,n,q)
        key = i,G,case
        if key not in seen:
            seen[key] = check(i,G,case)
        K[i,q,seen[key]]+=1
    assert len(seen)==12
    print('Terminal data',len(high),'distinct checks',len(seen))
    for k,n in sorted(K.items()):
        print(*k,n)
    print('Higher powers excluded.')

if __name__=='__main__':
    main()
