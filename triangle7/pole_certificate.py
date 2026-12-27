"""Exact finite checks in pole.md, Python 3.10+ and standard library.

Run in this directory with ./pole_filter | python3 pole_certificate.py.
All elimination is over the rationals, using primitive integer rows.
"""
import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd
from singular_certificate import (PROFILES, POWERS, mul, plus, sub, lin,
                                  symmetries, forbidden)

assert __debug__

def times(v,k):
    return tuple(a*k for a in v)

def primitive(v):
    g = gcd(*v)
    if not g:
        return v
    if next(x for x in v if x)<0:
        g = -g
    return tuple(x//g for x in v)

def cut(v,j,w):
    h,k = w[j],v[j]
    if not k:
        return v if h==1 else times(v,h)
    return tuple(h*a-k*b for a,b in zip(v,w))

def remainder(v,M):
    for j,w in M:
        v = cut(v,j,w)
    return v

def append(M,v):
    v = primitive(remainder(v,M))
    if not any(v):
        return M
    j = next(i for i,x in enumerate(v) if x)
    a = [(k,primitive(cut(w,j,v)) if w[j] else w) for k,w in M]
    return tuple(sorted(a+[(j,v)]))

class Span:
    def __init__(self):
        self.pivots = {}
    def row(self,v):
        j = 0
        while True:
            while j<len(v) and v[j]==0:
                j+=1
            if j==len(v) or j not in self.pivots:
                return j,v
            v = primitive(cut(v,j,self.pivots[j]))
    def add(self,v):
        j,v = self.row(v)
        if j<len(v):
            self.pivots[j] = primitive(v)
    def contains(self,v):
        return self.row(v)[0]==len(v)

def normal(t,c,slope):
    # The eigen-coordinates of a+b*r are a+3*b and a+5*b.
    z = [(0,0)]*2
    for i,j in zip(t[:5]+c[0],t[5:]+c[1]):
        x,y = int(i),int(j)*slope
        b = (y-x)*4%7
        z.append(((x-3*b)%7,b))
    return z

def canonical(p,n):
    best = None
    for sign,perm in symmetries(p):
        d = [n[i] for i in perm]+[n[-1]]
        if sign<0:
            d = [(a+b,-b) for a,b in d]
        a = mul(sub(d[0],d[1]),(2,2))  # inverse of r^2-1 modulo 7
        b = plus(d[0],a)
        t = [sub(plus(d[j],mul(a,POWERS[p[j]])),b)
             for j in range(2,7)]+[sub(d[-1],b)]
        for k in (0,2,4):
            q = tuple(v%7 for u in t for v in mul(POWERS[k],u))
            scale = pow(next(v for v in q if v),-1,7)
            r = tuple(v*scale%7 for v in q)
            if best is None or r<best:
                best = r
    return ''.join(map(str,best))

@lru_cache(None)
def allterms(i):
    # 6 by 6 minors of [M | e_+ - Y^(-m) e_-] on the horizontal pole.
    # v[0:12] = complex linear exponent on t2,...,t6,c,
    # v[12] = extra vertical coefficient of m.
    # w = 7 times the height, with c eliminated.
    p = PROFILES[i]
    out = []
    for missing in range(7):
        grouped = Counter()
        def rec(h,mask,v,sign):
            if h==6:
                grouped[v]+=sign
                return
            for j in range(8):
                col = 6 if j==7 else (h+p[j])%6
                if col==missing or mask>>col&1:
                    continue
                w = list(v)
                x = sign
                if j>=2:
                    w[2*j-4]+=POWERS[h][0]
                    w[2*j-3]+=POWERS[h][1]
                if j==7 and h%2:
                    w[12]-=1
                    x = -x
                if (mask>>col).bit_count()%2:
                    x = -x
                rec(h+1,mask|1<<col,tuple(w),x)
        rec(0,0,(0,)*13,1)
        z = []
        for v,e in grouped.items():
            if not e:
                continue
            u = v[10:12]
            w = [7*a+u[j%2] for j,a in enumerate(v[:10])]
            E = tuple(t for a,b in zip(w[::2],w[1::2])
                      for t in (b,a+b))+(7*v[12],)
            z.append((v[:12],E,e))
        out.append(z)
    return out

def groups(i,s):
    t = list(map(int,s))
    G = []
    for terms in allterms(i):
        V = [Counter() for j in range(49)]
        for v,w,e in terms:
            a = b = 0
            for j in range(0,12,2):
                a+=v[j]*t[j]-v[j+1]*t[j+1]
                b+=v[j]*t[j+1]+v[j+1]*(t[j]+t[j+1])
            V[a%7+7*(b%7)][w]+=e
        for b in range(7):
            rows = sorted(V[7*b:7*b+7],key=len)
            for x in rows[1:]:
                z = Counter(x)
                z.subtract(rows[0])
                q = [(v,e) for v,e in z.items() if e]
                if q:
                    assert sum(e for v,e in q)==0
                    G.append(q)
    return sorted(G,key=len)

def coords(v):
    # Complex equation v=0, in the real coordinates of t2,...,t6,m.
    a = tuple(z for x,y in zip(v[::2],v[1::2]) for z in (x,-y))+(0,)
    b = tuple(z for x,y in zip(v[::2],v[1::2]) for z in (y,x+y))+(0,)
    return a,b

def units(n):
    return [tuple(int(i==j) for j in range(n)) for i in range(n)]

# Store the upper triangle of a symmetric matrix.
def square(v):
    return tuple(x*y for j,x in enumerate(v) for y in v[j:])

def product_row(v,w):
    return tuple(x*b+y*a for j,(x,y) in enumerate(zip(v,w))
                 for a,b in zip(v[j:],w[j:]))

@lru_cache(None)
def weighted(v,k):
    return times(v,k),times(square(v),k)

def moments(G):
    A = Span()
    Q = Span()
    for g in G:
        a,b = zip(*(weighted(v,k) for v,k in g))
        A.add(tuple(map(sum,zip(*a))))
        Q.add(tuple(map(sum,zip(*b))))
    return A,Q

def close(i,G):
    A,Q = moments(G)
    F = forbidden(PROFILES[i])
    tests = sorted({coords(v) for f in F for v in f})
    def done():
        return any(all(A.contains(w) for v in f for w in coords(v)) for f in F)
    previous = set()
    E = units(11)
    while True:
        if done():
            return True,A
        fresh = set(A.pivots.values())-previous
        previous.update(fresh)
        for row in fresh:
            for e in E:
                Q.add(product_row(row,e))
        n = len(A.pivots)
        for a,b in tests:
            c = plus(a,b)
            if Q.contains(plus(square(a),plus(square(b),square(c)))):
                A.add(a)
                A.add(b)
            else:
                for w in (a,b,c):
                    if Q.contains(square(w)):
                        A.add(w)
        if len(A.pivots)==n:
            return False,A

class Cancel:
    """Branch on equal exponents, as in singular.md, now over Q."""
    def __init__(self,G,bad):
        self.G = G
        self.bad = bad
        self.seen = set()
        self.lines = []
    def excluded(self,M):
        return any(all(not any(remainder(w,M)) for w in f) for f in self.bad)
    def search(self,M):
        if M in self.seen:
            return
        self.seen.add(M)
        if self.excluded(M):
            return
        for g in self.G:
            H = Counter()
            for v,c in g:
                H[remainder(v,M)]+=c
            p = [x for x,z in H.items() if z>0]
            if not p:
                continue
            n = [x for x,z in H.items() if z<0]
            assert n
            if len(n)>len(p):
                p,n = n,p
            for y in n:
                self.search(append(M,sub(p[0],y)))
            return
        self.lines.append(M)

def residual(i,s,G,A):
    if s in ('000000010600','000000116600'):
        return 'one'
    if s in ('000101060600','001111666600') and i==0:
        C = lin((3,1),(6,1),(5,-1),(4,-1))
        assert all(A.contains(v) for v in coords(C))
        return 'paired'
    if s in (('000106010600','001166116600') if i==0 else
             ('000106601000','001166512600')):
        assert all(A.contains(v) for v in coords(lin((2,1))))
        return 'columns'
    p = PROFILES[i]
    bad = [tuple(w for v in f for w in coords(v)) for f in forbidden(p)]
    bad.append((units(11)[-1],))
    check = Cancel(G,bad)
    M = ()
    for w in A.pivots.values():
        M = append(M,w)
    check.search(M)
    for M in check.lines:
        H = Counter()
        for v,w,k in allterms(i)[6]:
            assert v[10:]==(0,0)
            x,y = coords(v[:10])
            H[remainder(x,M),remainder(y,M)]+=k
        assert not any(H.values())  # D is identically zero.
    return 'branch'

def main():
    counts = Counter()
    reps = set()
    for line in sys.stdin:
        i,t,c = line.split()
        i = int(i)
        counts[i]+=1
        for slope in (1,3):
            reps.add((i,canonical(PROFILES[i],normal(t,c,slope))))
    assert counts=={0:663,1:756}
    assert len(reps)==285
    K = Counter()
    for i,s in sorted(reps):
        G = groups(i,s)
        done,A = close(i,G)
        code = 'quadratic' if done else residual(i,s,G,A)
        K[i,code]+=1
        if not done:
            print('Profile',i,s,code,flush=True)
    print('Classes',dict(K))
    from pole_pair import verify
    verify()
    print('All first-level pole cases excluded.')

if __name__=='__main__':
    main()
