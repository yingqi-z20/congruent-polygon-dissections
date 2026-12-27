"""Exact certificate for singular.md. Python 3.10+, standard library only.

Run the C++ finite field filter first, then pipe its output to this file.
R = Z[r], r^2 = r - 1. Pairs (a,b) denote a + b*r.
"""
import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import combinations, permutations, product
from math import gcd

assert __debug__
PROFILES = [(0,2,4,0,3,0,3), (0,2,4,0,3,2,5)]
POWERS = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
ZERO = (0,) * 10

def mul(u, v):
    a,b = u
    c,d = v
    return a*c-b*d, a*d+b*c+b*d

def plus(u, v):
    return tuple(x+y for x,y in zip(u,v))

def sub(u, v):
    return tuple(x-y for x,y in zip(u,v))

def divide(u, v):
    a,b = v
    q = a*a+a*b+b*b
    return mul(u, (Fraction(a+b,q), Fraction(-b,q)))

def inv5(u):
    a,b = u
    q = pow(a*a+a*b+b*b,-1,5)
    return ((a+b)*q%5,-b*q%5)

def residue(s):
    return [(0,0)]*2 + list(zip(map(int,s[:5]), map(int,s[5:])))

def encode5(t):
    return ''.join(str(u[j]%5) for j in (0,1) for u in t[2:])

@lru_cache(None)
def symmetries(p):
    out = []
    for sign in (1,-1):
        for shift in range(6):
            d = [(shift + sign*i)%6 for i in p]
            if sorted(d) != sorted(p):
                continue
            for perm in permutations(range(7)):
                if all(d[perm[j]] == p[j] for j in range(7)):
                    out.append((sign,perm))
    return out

def canonical(p,s):
    # Reflections act by conjugation up to a common scalar, which is
    # removed by the last normalization.
    t = residue(s)
    best = s
    for sign,perm in symmetries(p):
        u = [t[i] for i in perm]
        if sign < 0:
            u = [(a+b,-b) for a,b in u]
        b = mul(sub(u[0],u[1]), inv5(sub(POWERS[2],POWERS[0])))
        a = plus(u[0],b)
        v = [sub(plus(x,mul(b,POWERS[d])),a) for x,d in zip(u,p)]
        k = inv5(next(w for w in v if w[0]%5 or w[1]%5))
        best = min(best, encode5([mul(x,k) for x in v]))
    return best

def times(z,v):
    a,b = z
    return tuple(y for i,j in zip(v[::2],v[1::2])
                 for y in (a*i-b*j, a*j+b*i+b*j))

def normalized(v):
    # Primitive integer representative, with first nonzero entry real.
    if v == ZERO:
        return v
    a,b = next((i,j) for i,j in zip(v[::2],v[1::2]) if i or j)
    if b:
        v = times((a+b,-b),v)
    g = gcd(*v)
    if next(x for x in v if x)<0:
        g = -g
    return tuple(x//g for x in v)

def cut(v,item):
    j,w = item
    z,h = (v[j],v[j+1]),w[j]
    # The factor h is the same for every exponent, including z=0.
    if z == (0,0):
        return v if h==1 else tuple(h*x for x in v)
    return tuple(h*x-y for x,y in zip(v,times(z,w)))

def remainder(A,v):
    return reduce(cut,A,v)

def append(A,v):
    z = normalized(remainder(A,v))
    if z == ZERO:
        return A
    j = next(i for i,x in enumerate(z) if x)
    assert j%2==0 and z[j+1]==0
    item = j,z
    B = [(k, normalized(cut(u,item)) if u[j] or u[j+1] else u)
         for k,u in A]
    return tuple(sorted(B+[item]))

def lin(*items):
    x = [0]*14
    for i,z in items:
        a,b = (z,0) if isinstance(z,int) else z
        x[2*i] += a
        x[2*i+1] += b
    return tuple(x[4:])

def forbidden(p):
    out = []
    for i,j,k in product(*[[a for a,g in enumerate(p) if g==d]
                           for d in (0,2,4)]):
        tail = [q for q in range(7) if q not in (i,j,k)]
        a = tail[0]
        for b in tail[1:]:
            if (p[a]-p[b])%6 != 3:
                continue
            u,v = [q for q in tail if q not in (a,b)]
            assert (p[u]-p[v])%6 == 3
            L = lin((i,1),(j,POWERS[2]),(k,POWERS[4]))
            C = lin((a,1),(b,1),(u,-1),(v,-1))
            R = lin((a,1),(b,-1),(u,POWERS[(p[a]-p[u]+3)%6]),
                    (v,POWERS[(p[a]-p[u])%6]))
            O = lin((i,2),(j,2),(k,2),(a,-3),(b,-3))
            out.extend([(L,C),(L,R),(C,O)])
    for i in range(7):
        for j in range(i):
            if p[i] == p[j]:
                out.append((lin((i,1),(j,-1)),))
    return out

@lru_cache(None)
def minors(p):
    # Expand all 6 by 6 minors of [M, e_+, e_-]. Multiply exponents by
    # seven, so that 7c = sum(t_i) eliminates the centroid variable.
    out = []
    for cols in combinations(range(8),6):
        grouped = Counter()
        def rec(h,mask,v,sign):
            if h == 6:
                grouped[v] += sign
                return
            for i in range(8):
                j = (h+p[i])%6 if i<7 else 6+h%2
                if j not in cols or (mask>>j)&1:
                    continue
                w = list(v)
                if i == 7:
                    for l in range(10):
                        w[l] += POWERS[h][l%2]
                elif i>=2:
                    for l in range(2):
                        w[2*i-4+l] += 7*POWERS[h][l]
                s = -sign if (mask>>j).bit_count()%2 else sign
                rec(h+1,mask|(1<<j),tuple(w),s)
        rec(0,0,ZERO,1)
        out.append([(v,k) for v,k in grouped.items() if k])
    return sorted(out,key=len)

def projected(v,t):
    a = b = 0
    for (x,y),i,j in zip(t,v[::2],v[1::2]):
        a += x*i-y*j
        b += x*j+y*i+y*j
    return a%5,b%5

class Check:
    def __init__(self,p,s):
        self.p = p
        self.t = residue(s)[2:]
        self.groups = []
        self.seen = set()
        self.forbidden = forbidden(p)
        self.lines = []
    def valid(self,A):
        return all(projected(v,self.t)==(0,0) for _,v in A)
    def search(self,A):
        if A in self.seen:
            return
        self.seen.add(A)
        if not self.valid(A):
            return
        if any(all(remainder(A,v)==ZERO for v in f) for f in self.forbidden):
            return
        assert len(A)<5
        for g in self.groups:
            h = Counter()
            for v,k in g:
                h[remainder(A,v)] += k
            pos = [v for v,k in h.items() if k>0]
            if not pos:
                continue
            # In dimension one any new independent relation gives t=0.
            if len(A)==4:
                return
            neg = [v for v,k in h.items() if k<0]
            assert neg
            if len(pos)<len(neg):
                pos,neg = neg,pos
            for w in neg:
                self.search(append(A, sub(pos[0],w)))
            return
        assert len(A)==4
        self.lines.append(A)
    def run(self):
        A = ()
        for terms in minors(self.p):
            grouped = [[] for _ in range(25)]
            for v,k in terms:
                a,b = projected(v,self.t)
                grouped[5*a+b].append((v,k))
            for g in grouped:
                if not g:
                    continue
                if sum(k for _,k in g) != 0:
                    return
                # First moment of each cancelling class.
                w = tuple(sum(k*v[j] for v,k in g) for j in range(10))
                if w != ZERO:
                    A = append(A,w)
                    if not self.valid(A):
                        return
                self.groups.append(g)
        self.groups.sort(key=len)
        self.search(A)

# Small exact determinant for the centres argument in singular.md.
def centre_polynomial(right):
    M = []
    for sign in (1,-1):
        for i in range(3):
            def exp(a,b):
                x,y = POWERS[2*i]
                return sign*x*a,sign*y*a,sign*x*b,sign*y*b
            row = [(int(sign<0),exp(-2,-2) if right else exp(-4,0)),
                   (2+i,exp(3,0))]
            if right:
                row.append((2+(i+1)%3,exp(0,3)))
            if sign>0:
                row.append((5,exp(0,0)))
            M.append(row)
    out = Counter()
    def rec(i,mask,v,s):
        if i==6:
            out[v]+=s
            return
        for j,e in M[i]:
            if not (mask>>j)&1:
                rec(i+1,mask|(1<<j),plus(v,e),
                    -s if (mask>>j).bit_count()%2 else s)
    rec(0,0,(0,0,0,0),1)
    return {v:k for v,k in out.items() if k}

def centre_checks():
    f = centre_polynomial(False)
    assert len(f)==6 and all(v[2:]==(0,0) for v in f)
    f = centre_polynomial(True)
    assert len(f)==30
    v = next(iter(f))
    candidates = set()
    for w in f:
        if f[w]*f[v]<0:
            d = sub(v,w)
            if d[2:]==(0,0):
                candidates.add(None)   # first centre zero
            else:
                candidates.add(divide((-d[0],-d[1]),d[2:]))
    valid = set()
    for k in candidates:
        sums = Counter()
        for v,c in f.items():
            a = v[2:] if k is None else plus(v[:2],mul(v[2:],k))
            sums[a]+=c
        if not any(sums.values()):
            valid.add(k)
    assert valid=={(-1,0)}
    print('Centre checks passed, surviving ratio -1.')

# Exceptional complex lines. These are the actual shifts with the
# centroid of the target subtracted, in units of a complex parameter v.
B = [(-1,0),(-1,0),(-1,0),(1,0),(1,-1),(1,0),(0,1)]
C = [(-2,0),(-2,0),(2,1),(0,2),(1,-1),(0,-4),(1,2)]

def on_line(A,b):
    t = [sub(v,b[0]) for v in b[2:]]
    for _,w in A:
        v = (0,0)
        for i in range(5):
            v = plus(v,mul(t[i],w[2*i:2*i+2]))
        if v!=(0,0):
            return False
    return True

def clip(Q,a,b,c):
    def val(z):
        return a*z[0]+b*z[1]+c
    out = []
    for x,y in zip(Q,Q[1:]+Q[:1]):
        f,g = val(x),val(y)
        if f>=0:
            out.append(x)
        if f*g<0:
            out.append(tuple((u*g-v*f)/Fraction(g-f) for u,v in zip(x,y)))
    return out

def apex_check(b):
    p = PROFILES[1]
    vertices = [(2,-1),(-1,2),(-1,-1)]
    count = 0
    for choices in product(range(7),repeat=3):
        Q = [(-10,-10),(-10,10),(10,10),(10,-10)]
        for V,j in zip(vertices,choices):
            for k in range(7):
                g = POWERS[(p[k]-p[j])%6]
                x,y = mul(g,V)
                a,d = sub(b[k],mul(g,b[j]))
                Q = clip(Q,a,-d,x+1)
                Q = clip(Q,d,a+d,y+1)
                Q = clip(Q,-a-d,-a,1-x-y)
                if not Q:
                    break
            if not Q:
                break
        if Q:
            count+=1
            assert b==C
            def good(j):
                for z in Q:
                    x,y = mul(POWERS[2*j],z)
                    if x!=y or not (Fraction(1,3)<=-x<=Fraction(1,2)):
                        return False
                return True
            assert any(good(j) for j in range(3))
    assert count==(0 if b==B else 6)
    print('Exceptional line, feasible corner assignments',count)

def main():
    centre_checks()
    apex_check(B)
    apex_check(C)
    residues = [set(),set()]
    for line in sys.stdin:
        i,s = line.split()
        assert len(s)==10 and all(x in '01234' for x in s)
        residues[int(i)].add(s)
    assert list(map(len,residues))==[3724,2649]
    for i,p in enumerate(PROFILES):
        reps = sorted({canonical(p,s) for s in residues[i]})
        print('Profile',i,'representatives',len(reps),flush=True)
        n = nodes = 0
        lines = Counter()
        for s in reps:
            check = Check(p,s)
            check.run()
            n += bool(check.seen)
            nodes += len(check.seen)
            for A in check.lines:
                assert i==1
                if on_line(A,B):
                    lines['B']+=1
                else:
                    assert on_line(A,C)
                    lines['C']+=1
        print('Exact branching started on',n,'visited',nodes,'lines',dict(lines))
    print('All identically singular direct cases excluded.')

if __name__=='__main__':
    main()
