"""Exact finite calculation for the rank reduction in rank.md.
Run with Python >= 3.10 and NumPy, with assertions enabled.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import gcd, lcm
from time import perf_counter

import numpy as np

if not __debug__:
    raise RuntimeError("Keep the assertions enabled")

# Vectors of ten coefficients are integer linear forms in the coordinates
# x_j, y_j (j=2,...,6), where t_j=x_j+i*sqrt(3)*y_j.
Z = (0,)*10
O = Z, Z

def unit(j):
    return tuple(int(i==j) for i in range(10))

def combine(a,x,b,y):
    return tuple(a*u+b*v for u,v in zip(x,y))

def plus(P,Q):
    return tuple(combine(1,x,1,y) for x,y in zip(P,Q))

def minus(P,Q):
    return tuple(combine(1,x,-1,y) for x,y in zip(P,Q))

def primitive(v):
    d = gcd(*v)
    if not d:
        return v
    if next(a for a in v if a)<0:
        d = -d
    return tuple(a//d for a in v)

def R(j,h=0,flip=False):
    """Coordinates of 2 omega^h S^flip t_j."""
    if j<2:
        return O
    x = unit(2*j-4)
    y = tuple((-1 if flip else 1)*a for a in unit(2*j-3))
    k = h%3
    if k==0:
        return combine(2,x,0,y),combine(0,x,2,y)
    if k==1:
        return combine(-1,x,-3,y),combine(1,x,-1,y)
    return combine(-1,x,3,y),combine(-1,x,-1,y)

class Space:
    """Homogeneous rational linear relations, stored as primitive rows."""
    def __init__(self,key=()):
        self.rows = dict(key)
        self.memo = {}

    def key(self):
        return tuple(sorted(self.rows.items()))

    def dim(self):
        return 10-len(self.rows)

    def reduce(self,v):
        if v not in self.memo:
            w = v
            for i,r in self.rows.items():
                if w[i]:
                    w = primitive(combine(r[i],w,-w[i],r))
            self.memo[v] = w
        return self.memo[v]

    def kills(self,P):
        return all(not any(self.reduce(v)) for v in P)

    def insert(self,v):
        w = primitive(self.reduce(v))
        if not any(w):
            return
        t = next(i for i,a in enumerate(w) if a)
        for i,r in list(self.rows.items()):
            if r[t]:
                self.rows[i] = primitive(combine(w[t],r,-r[t],w))
        self.rows[t] = w
        self.memo.clear()

    def join(self,P):
        T = Space(self.key())
        for v in P:
            T.insert(v)
        return T

    def project(self,D):
        # Unlike reduce(), all forms are evaluated on the same scale,
        # so equality and subtraction are preserved.
        d = lcm(*(r[i] for i,r in self.rows.items()))
        def elim(v):
            u = tuple(d*x for x in v)
            for i,r in self.rows.items():
                if u[i]:
                    assert u[i]%r[i]==0
                    u = combine(1,u,-u[i]//r[i],r)
            return u
        H = {v:elim(v) for P in D for v in P}
        B = Counter()
        for P,c in D.items():
            B[tuple(H[v] for v in P)] += c
        return {P:c for P,c in B.items() if c}

def minors(p):
    # Each entry is a list (sign, exponent) for a difference of two rows.
    A = [[[] for j in range(6)] for i in range(4)]
    for f,h,j in product(range(2),range(3),range(7)):
        k = (h+(-1 if f else 1)*p[j])%3+3*(f^(p[j]//3))
        for i in range(2):
            if h in (2,i):
                A[2*f+i][k].append((1 if h==i else -1,R(j,h,f)))
    for C in combinations(range(6),4):
        B = Counter()
        for q in permutations(C):
            sig = (-1)**sum(a>b for a,b in combinations(q,2))
            for (a,U),(b,V),(c,W),(d,X) in product(*(A[i][j] for i,j in enumerate(q))):
                B[plus(plus(U,V),plus(W,X))] += sig*a*b*c*d
        yield {P:c for P,c in B.items() if c}

def profiles():
    # (p, direct multiplicity r, argument of gamma as power of omega)
    yield (0,1,3,4,4,5,5),2,2
    yield (0,1,0,0,2,3,3),5,0
    yield (0,1,1,2,2,4,5),5,0
    yield (0,1,2,2,2,3,3),5,2
    yield (0,1,0,1,2,4,5),5,2
    yield (0,1,2,0,0,3,3),5,0
    yield (0,1,2,0,1,3,5),5,0

def projective(S):
    free = [i for i in range(10) if i not in S.rows]
    for t,j in enumerate(free):
        for y in product(range(5),repeat=len(free)-t-1):
            v = [0]*10
            v[j] = 1
            for k,a in zip(free[t+1:],y):
                v[k] = a
            for k,r in S.rows.items():
                v[k] = -sum(a*b for a,b in zip(v,r))*pow(r[k],-1,5)%5
            yield v

class Arrays:
    """Fast necessary tests by residue classes. All matrix products are integer."""
    def __init__(self,Ds):
        self.Ds = Ds
        self.points = list(dict.fromkeys(P for D in Ds for P in D))
        pos = {P:i for i,P in enumerate(self.points)}
        self.A = np.array(self.points,dtype=np.int32)
        self.index = []
        L,W,I = [],[],[]
        for i,D in enumerate(Ds):
            if not D:
                continue
            idx = np.array([pos[P] for P in D],dtype=np.int32)
            coeff = np.array(list(D.values()),dtype=np.int32)
            self.index.append((idx,coeff))
            L.extend(idx)
            W.extend(coeff)
            I.extend([25*i]*len(D))
        self.L = np.array(L,dtype=np.int32)
        self.I = np.array(I,dtype=np.int32)
        # |entry|<=m. Character probe scalar products <= 320 m.
        # All accumulated sums are bounded by max(m,10) sum |coeff|.
        m = max(abs(a) for P in self.points for v in P for a in v)
        w = max(sum(map(abs,D.values())) for D in Ds)
        assert max(320*m,max(m,10)*w,len(L))<2**30
        C = np.array(W,dtype=np.int32)
        self.moments = np.column_stack([C,self.A[self.L].reshape(-1,20)*C[:,None]])

    def screen(self,S):
        vec = np.array(list(projective(S)),dtype=np.int32)
        assert len(vec)==(5**S.dim()-1)//4
        table = np.array([pow(3,i,11) for i in range(5)],dtype=np.int32)
        for a,b in product(range(5),repeat=2):
            if not a and not b:
                continue
            H = (a*self.A[:,0,:]+b*self.A[:,1,:]).T
            for idx,w in self.index:
                if not len(vec):
                    return []
                h = H[:,idx]
                ok = []
                for i in range(0,len(vec),1024):
                    x = vec[i:i+1024]
                    y = table[(x@h)%5]@w
                    ok.append(x[y%11==0])
                vec = np.vstack(ok)
        return vec

    def lift(self,S,v):
        h = (self.A@v)%5
        k = h[:,0]+5*h[:,1]
        T = np.zeros((25*len(self.Ds),21),dtype=np.int32)
        np.add.at(T,self.I+k[self.L],self.moments)
        if np.any(T[:,0]):
            return None, None
        U = Space(S.key())
        for w in T[:,1:].reshape(-1,10):
            if np.any(w):
                U.insert(tuple(map(int,w)))
                if U.dim()<=1:
                    break
        return U,k

    def bins(self,k):
        val = dict(zip(self.points,k))
        A = []
        for D in self.Ds:
            G = defaultdict(dict)
            for P,w in D.items():
                G[val[P]][P] = w
            A.extend(G.values())
        return sorted(A,key=len)

def lines(x):
    # Allow swaps of the two pairs of equal orientations in profile 0.
    A = []
    for i,j in product(range(2),repeat=2):
        v = list(x[:2])
        for k,s in ((2,i),(6,j)):
            for h in (s,1-s):
                v.extend(x[k+2*h:k+2*h+2])
        A.append(tuple(combine(v[0],unit(l),-v[l],unit(0)) for l in range(1,10)))
    return A

def accepted(i,p,r):
    # A subspace is terminal if it forces a listed alternative.
    if i==0:
        yield from lines((2,-2,2,0,0,2,-3,1,-1,-1))
        yield from lines((6,2,-6,0,0,2,3,-1,-3,-3))
    if i<5:
        for j in range(2,r):
            if p[j]==2:
                yield R(j)
    if i==4:
        yield tuple(combine(4,unit(j),-a,unit(0))
                    for j,a in enumerate((4,0,2,2,-3,-1,-2,0,-1,-1)) if j)
        # q2=q4+(0,2)y, q3=q4+(3,1)y, q5=(3,-1)y, q6=(0,-2)y.
        y = unit(9)
        O1 = tuple(2*a for a in y)
        O2 = tuple(4*a for a in y)
        O3 = tuple(6*a for a in y)
        q = [R(j,-p[j]) for j in range(7)]
        yield (minus(minus(q[2],q[4]),(Z,O2))+
               minus(minus(q[3],q[4]),(O3,O1))+
               minus(q[5],(O3,tuple(-a for a in O1)))+
               minus(q[6],(Z,tuple(-a for a in O2))))
    if i>=5:
        yield minus(R(3),R(5,0,True))
    if i==5:
        yield minus(R(3),R(6,0,True))
        u = minus(R(3),R(4))
        v = minus(R(5),R(6))
        yield minus(u,v)
        yield plus(u,v)
    if i==6:
        yield plus(minus(R(4),R(5)),minus(R(6,1),R(3,1)))

class Proof:
    def __init__(self,i,profile):
        p,r,k = profile
        A = O
        for j in range(7):
            A = plus(A,R(j)) if j<r else minus(A,R(j,k,True))
        self.base = Space().join(A)
        if i>=5:
            self.base = self.base.join(R(2))
        self.arrays = Arrays([self.base.project(D) for D in minors(p)])
        self.forbid = [minus(R(j),R(l)) for j,l in combinations(range(7),2) if p[j]==p[l]]
        self.forbid.extend(R(j) for j in range(r,7))
        self.accept = list(accepted(i,p,r))
        self.visits = 0
        self.ends = Counter()

    def terminal(self,S):
        if S.dim()==0 or any(S.kills(C) for C in self.forbid):
            return True
        for j,C in enumerate(self.accept):
            if S.kills(C):
                self.ends[j] += 1
                return True
        return False

    def branch(self,S,k):
        if S.key() in self.cache:
            return
        self.cache.add(S.key())
        self.visits += 1
        if self.terminal(S):
            return
        while k<len(self.groups):
            B = S.project(self.groups[k])
            if B:
                break
            k += 1
        if k==len(self.groups):
            raise AssertionError(("unclassified",S.key()))
        if S.dim()==1:
            return
        P = max(B,key=lambda t:abs(B[t]))
        for Q,w in B.items():
            if w*B[P]<0:
                T = S.join(minus(P,Q))
                assert T.dim()<S.dim()
                self.branch(T,k)

    def run(self):
        vec = self.arrays.screen(self.base)
        keep = 0
        for v in vec:
            S,k = self.arrays.lift(self.base,v)
            if S is None or self.terminal(S):
                continue
            self.groups = self.arrays.bins(k)
            self.cache = set()
            self.branch(S,0)
            keep += 1
        return len(vec),keep,self.visits,sum(self.ends.values())

if __name__=="__main__":
    for i,t in enumerate(profiles()):
        start = perf_counter()
        Q = Proof(i,t)
        print(i,Q.run(),round(perf_counter()-start,2),flush=True)
    print("OK")
