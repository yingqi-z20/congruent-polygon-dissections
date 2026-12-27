"""Replay finite tests for mixed.md. Requires Python >=3.10, z3-solver and python-sat.
Do not run with -O.  All input geometry consists of integer linear forms.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from math import gcd, isqrt
from operator import mul
from pathlib import Path
from time import perf_counter
import gzip
import json
import sys

from pysat.solvers import Solver
import z3

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

# Signed coordinate permutations.  g=6+u is the negative of permutation u.
PERM = ((0,1,2), (1,2,0), (2,0,1), (0,2,1), (2,1,0), (1,0,2))
POS = range(6)
ALL = range(12)
def code(p):
    return ''.join('0123456789AB'[i] for i in p)

def sign(g):
    return 1 if g<6 else -1

def product_index(i,j):
    t=tuple(PERM[j%6][h] for h in PERM[i%6])
    return PERM.index(t)+6*((i//6)^(j//6))
TAB=tuple(tuple(product_index(i,j) for j in ALL) for i in ALL)

def weighted_norm(u,v,w):
    return u*u+v*v+w*w-u*v-v*w-w*u

def singular(p):
    for s in (1,-1):
        x=[p.count(i)+s*p.count(i+6) for i in POS]
        if weighted_norm(*x[:3])==weighted_norm(*x[3:]):
            return True
    return False

def twist(p):
    return all((g<6)==(g%6<3) for g in p) or all((g<6)!=(g%6<3) for g in p)

def kind(p):
    if max(p[:3])>=6:
        return 0
    return len({PERM[g][i] for i,g in enumerate(p[:3])})

def canonical(p,ordered):
    items=[]
    for i in POS:
        q=tuple(TAB[i][p[PERM[i][k]]] for k in range(3))+tuple(TAB[i][v] for v in p[3:])
        for j in (POS if ordered else ALL):
            r=tuple(TAB[g][j] for g in q)
            items.append(r[:3]+tuple(sorted(r[3:])) if ordered else tuple(sorted(r)))
    return min(items)

@lru_cache(None)
def enumerate_types():
    base=set()
    for p in combinations_with_replacement(ALL,7):
        if len({g%6<3 for g in p})<2 or len({g<6 for g in p})<2:
            continue
        if singular(p):
            base.add(canonical(p,False))
    assert len(base)==97 and sum(map(twist,base))==2
    cases=set()
    for p in base:
        for q in (p,tuple((u+6)%12 for u in p)):
            for corners in product(sorted(set(q)),repeat=3):
                if sum(g<6 for g in corners)<2:
                    continue
                if any(corners.count(g)>q.count(g) for g in corners):
                    continue
                if max(corners)>=6 and len({PERM[g%6][i] for i,g in enumerate(corners)})>1:
                    continue
                tail=list(q)
                for g in corners:
                    tail.remove(g)
                cases.add(canonical(corners+tuple(tail),True))
    assert len(cases)==2709
    retained={code(p):p for p in cases if kind(p)!=3 or sum(g>=6 for g in p)==1}
    assert len(retained)==2366
    assert sum(map(twist,retained.values()))==20
    return retained

# Every coefficient vector has length 13.
DIM=13
ZERO=(0,)*DIM
def unit(i):
    return tuple(int(j==i) for j in range(DIM))
def add(v,w):
    return tuple(a+b for a,b in zip(v,w))
def sub(v,w):
    return tuple(a-b for a,b in zip(v,w))
def times(c,v):
    return tuple(c*x for x in v)
def dot(v,w):
    return sum(map(mul,v,w))
def total(rows):
    return tuple(map(sum,zip(*rows)))
def primitive(v):
    d=gcd(*v)
    if not d:
        return v
    if next(k for k in v if k)<0:
        d=-d
    return tuple(k//d for k in v)

# Integer row reduction.  The form computed by reduce() represents H times
# the original linear function whenever the displayed equations hold.
class Chart:
    def __init__(self,p,H):
        assert isinstance(H,int) and H>0
        self.p=p
        self.H=H
        self.k=kind(p)
        self.q=tuple(PERM[g%6] for g in p)
        self.s=tuple(map(sign,p))
        self.full={self.q[i][i] for i in range(3)}
        N,W=unit(0),unit(1)
        M=[W if i in self.full else unit(2+i) for i in range(3)]
        if not self.k:
            assert len(self.full)==1
            i,j=sorted(set(range(3))-self.full)
            M[j]=sub(W,M[i])
        D=sub(total(M),W)
        T=[]; B=[]
        for j in range(7):
            d=sub(N,W if self.s[j]>0 else D)
            if j<3:
                v=tuple(d if i==j else ZERO for i in range(3))
            else:
                a,b=unit(2*j-1),unit(2*j)
                v=a,b,sub(sub(d,a),b)
            T.append(v)
            B.append(tuple(v[i] if self.s[j]>0 else add(v[i],M[self.q[j][i]]) for i in range(3)))
        self.rows={}
        # Only insert a row after directly verifying the left-null identity.
        for weighted in (False,True):
            for h in self.nulls(weighted):
                assert sum(h)==0 and any(h)
                for k in range(3):
                    assert sum((1 if weighted else self.s[j])*h[i]
                               for j in range(7) for i in range(3) if self.q[j][i]==k)==0
                self.insert(total(times(h[i]*(self.s[j] if weighted else 1),B[j][i])
                            for j in range(7) for i in range(3)))
        self.N,self.W,self.D=map(self.reduce,(N,W,D))
        self.M=tuple(map(self.reduce,M))
        self.T=tuple(tuple(map(self.reduce,t)) for t in T)
        self.B=tuple(tuple(map(self.reduce,b)) for b in B)
        assert all(total(b)==sub(self.N,times(s,self.W)) for b,s in zip(self.B,self.s))

    def nulls(self,weighted):
        a=[[sum((1 if weighted else self.s[j]) for j in range(7) if self.q[j][i]==k)
            for i in range(3)] for k in range(3)]
        for x,y,z in a:
            if x!=z or y!=z:
                h=(y-z,z-x,x-y)
                return [h] if all(dot(h,r)==0 for r in a) else []
        return [(1,-1,0),(0,1,-1)]

    def insert(self,v):
        for j,r in self.rows.items():
            if v[j]:
                v=primitive(sub(times(r[j],v),times(v[j],r)))
        if not any(v):
            return
        v=primitive(v)
        j=next(i for i,c in enumerate(v) if c)
        for k,r in self.rows.items():
            if r[j]:
                self.rows[k]=primitive(sub(times(v[j],r),times(r[j],v)))
        self.rows[j]=v

    def reduce(self,v):
        u=times(self.H,v)
        for j,r in self.rows.items():
            assert self.H%r[j]==0
            u=sub(u,times(v[j]*(self.H//r[j]),r))
        return u

    def back(self,x,j):
        v,e=x
        inv=tuple(self.q[j].index(k) for k in range(3))
        y=tuple(times(self.s[j],sub(v[i],self.B[j][i])) for i in inv)
        return y,tuple(self.s[j]*e[i] for i in inv)

    # Closed linear inequalities plus strict ones, with Boolean connectives.
    # All lengths are multiplied by H.  Absolute scale is fixed by N=1.
    def outer(self):
        g=z3.SolverFor("QF_LRA")
        g.set("arith.solver",2)  # exact rational simplex
        g.push()                 # retain the incremental arithmetic engine
        a=[z3.Real(f"z{i}") for i in range(DIM)]
        cache={}
        def f(r):
            if r not in cache:
                cache[r]=z3.Sum([x*u for x,u in zip(r,a) if x]) if any(r) else z3.RealVal(0)
            return cache[r]
        H=self.H
        g.add(a[0]==1)
        for r in self.rows.values():
            g.add(f(r)==0)
        w,d=f(self.W),f(self.D)
        M=list(map(f,self.M))
        T=[list(map(f,t)) for t in self.T]
        B=[list(map(f,v)) for v in self.B]
        g.add(8*w>3*H,w<=d,d<=H)
        for m in M:
            g.add(14*m>H,m<=w)
        for v in T:
            for x in v:
                g.add(x>=0)
        c=[z3.Real(f"c{i}") for i in range(3)]
        g.add(z3.Sum(c)==w)
        for i in range(3):
            g.add(28*c[i]>H,28*(M[i]-c[i])>H)
            g.add(3*z3.Sum([B[j][i]+self.s[j]*c[self.q[j][i]] for j in range(7)])==7*H)
        for j,k in combinations(range(7),2):
            if self.p[j]!=self.p[k]:
                continue
            if j<3:
                g.add(z3.Or(T[j][0]!=T[k][0],T[j][1]!=T[k][1]))
            else:
                g.add(z3.Or(T[j][0]<T[k][0],z3.And(T[j][0]==T[k][0],T[j][1]<T[k][1])))
        E=[z3.Real(f"e{i}") for i in range(6)]
        for i in range(3):
            g.add(E[i]>=0,E[i]<=d-M[i],E[3+i]>=0,E[3+i]<=w-M[i])
        if self.k==1:
            for j in range(3,7):
                h=w if self.s[j]>0 else d
                for i in range(3):
                    g.add(z3.Or(T[j][i]!=H-h,M[self.q[j][i]]!=h))
            for i in set(range(3))-self.full:
                g.add(E[i]>0)
        for i in range(3):
            k,l=(i+1)%3,(i+2)%3
            lengths=[]; intervals=[]
            for j in range(7):
                q=self.q[j]
                e=E[q[i]+3*(self.s[j]<0)]
                lengths.append(z3.If(T[j][i]==0,e,0))
                low=T[j][k]+(w if self.s[j]>0 else d)-M[q[l]]
                high=T[j][k]+M[q[k]]
                intervals.append((z3.And(T[j][i]==0,e>0),low,high))
            g.add(z3.Sum(lengths)==H)
            for j,(active,_,high) in enumerate(intervals):
                g.add(z3.Implies(z3.And(active,high<H),
                      z3.Or([z3.And(ok,b<=high,end>high)
                             for r,(ok,b,end) in enumerate(intervals) if j!=r])))
        free=sorted(set(range(3))-self.full)
        for v in product(range(5),repeat=len(free)):
            r=16-dot(v,v)
            if r<0 or not any(v):
                continue
            g.add(4000*w>=1000*z3.Sum([x*(w-M[i]) for x,i in zip(v,free)])+
                  H*isqrt(1_000_000*r//7))
        return g,f

# In a coordinate test, positive perturbation means >= 0 for the underlying
# linear form.  Negative perturbation means > 0.  The sign pattern encodes
# V=(-a-b,a,b), a,b>0, with all signed permutations.
DIRECTIONS={(s*u,s*v,s*w) for s in (-1,1)
            for u,v,w in ((-1,2,3),(-1,3,2),(2,-1,3),(2,3,-1),(3,-1,2),(3,2,-1))}

def form13(v):
    assert len(v)==DIM and all(type(a) is int for a in v)
    return tuple(v)

# Variable 1 is true.  Sign tests are even variables, point labels odd >1.
class BooleanTests:
    def __init__(self,C):
        self.C=C
        self.atoms={}
        self.affine={}
        self.labels={}
        self.origins={}
        self.blocks=[]
        self.points=[]

    def literal(self,v,weak):
        if not any(v):
            return 1 if weak else -1
        r=primitive(v)
        same=next(x for x in v if x)>0
        key=r,weak if same else not weak
        if key not in self.atoms:
            k=2*(len(self.atoms)+1)
            self.atoms[key]=k
            self.affine[k]=key
        return self.atoms[key]*(1 if same else -1)

    def signs(self,x):
        v,e=x
        return [self.literal(v[i],e[i]>0) for i in range(3)]

    def insert(self,x):
        v,e=x
        assert e in DIRECTIONS and total(v)==self.C.N
        block=[]
        choices=[]
        for j in range(7):
            y=self.C.back(x,j)
            if y not in self.labels:
                k=2*len(self.labels)+3
                self.labels[y]=k
                self.origins[y]=(len(self.points),j)
                u,d=y
                for a in self.signs(y):
                    block.append([-k,a])
                for i in range(3):
                    block.append([-k,self.literal(sub(self.C.M[i],u[i]),d[i]<0)])
            choices.append(self.labels[y])
        block.append([-a for a in self.signs(x)]+choices)
        block.extend([-a,-b] for a,b in combinations(choices,2))
        self.blocks.append(block)
        self.points.append(x)

    def merge(self,y,z):
        assert y[1]==z[1] and total(y[0])==total(z[0])
        a,b=self.labels[y],self.labels[z]
        guard=[]
        for i in range(2):
            v=sub(y[0][i],z[0][i])
            guard.extend((-self.literal(v,True),-self.literal(times(-1,v),True)))
        self.blocks.append([guard+[a,-b],guard+[-a,b]])

    def reference(self,r):
        i,j=r
        assert 0<=i<len(self.points) and 0<=j<7
        return self.C.back(self.points[i],j)

    def read(self,X,F):
        for a,b,e in X:
            v,w=form13(a),form13(b)
            self.insert(((v,w,sub(sub(self.C.N,v),w)),tuple(e)))
        for y,z in F:
            self.merge(self.reference(y),self.reference(z))

def check(data,p):
    name,H,X,F,A,cuts=data
    assert code(p)==name
    C=Chart(p,H)
    Z=BooleanTests(C)
    Z.read(X,F)
    g,f=C.outer()
    lra=[]; ids=[]
    for v,w in A:
        r=form13(v)
        assert w in (0,1)
        lra.append(f(r)>=0 if w else f(r)>0)
        ids.append(Z.literal(r,bool(w)))
    cnf=[[1]]
    for block in Z.blocks:
        cnf.extend(block)
    with Solver(name='m22',bootstrap_with=cnf) as sat:
        for B in cuts:
            assert all(type(b) is int and 1<=abs(b)<=len(ids) for b in B)
            a=[ids[b-1] if b>0 else -ids[-b-1] for b in B]
            assert sat.solve(assumptions=a) is False
            g.add(z3.Or([z3.Not(lra[b-1]) if b>0 else lra[-b-1] for b in B]))
    assert g.check()==z3.unsat, name
    return len(X),len(F),len(cuts)

def main():
    t=perf_counter()
    cases=enumerate_types()
    if sys.argv[1:]==["--twist"]:
        cases={n:p for n,p in cases.items() if twist(p)}
        names=["twist"]
    else:
        assert not sys.argv[1:]
        names=["twist","mixed"]
    stats=Counter()
    for stem in names:
        file=Path(__file__).with_name(f"{stem}_witness.jsonl.gz")
        with gzip.open(file,"rt",encoding="ascii") as stream:
            for line in stream:
                data=json.loads(line)
                p=cases.pop(data[0])
                before=perf_counter()
                x,f,c=check(data,p)
                stats.update(cases=1,tests=x,equalities=f,cuts=c)
                if stats["cases"]%100==0 or perf_counter()-before>30:
                    print(data[0],dict(stats),round(perf_counter()-t,1),"s",flush=True)
    assert not cases
    print(dict(stats),"OK",round(perf_counter()-t,2),"s")

if __name__=="__main__":
    main()
