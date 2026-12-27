"""Independent integer verification of the local part of d3.md.

Read the exact linear spaces from d3_filter.cpp on stdin. No SAT, SMT
or geometry packages are needed to verify the accompanying witnesses.
"""
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import combinations, permutations, product
from math import gcd, lcm
from operator import or_
from pathlib import Path
import json
import sys

assert __debug__

p3=((0,1,2),(1,2,0),(2,0,1),(0,2,1),(2,1,0),(1,0,2))
patterns=((0,0,0,1,2,3,3),(0,1,1,2,2,4,5))

def unit(i):
    return tuple(int(j==i) for j in range(9))

def coord(j,i):
    if j<3:
        return unit(8 if i==j else -1)
    if i<2:
        return unit(2*j-6+i)
    return tuple(int(k==8)-int(k//2==j-3) for k in range(9))

facets=tuple(coord(j,i) for j in range(3,7) for i in range(3))

def eliminate(v,u,j):
    if v[j]==0:
        return v
    w=tuple(a*u[j]-b*v[j] for a,b in zip(v,u))
    return normalize(w) if any(w) else w

def append(A,v):
    for j,u in A:
        v=eliminate(v,u,j)
    if not any(v):
        return A
    j=next(i for i,a in enumerate(v) if a)
    if j==8:
        return None
    if v[j]<0:
        v=minus(v)
    return tuple((k,eliminate(u,v,j)) for k,u in A)+((j,v),)

def vertices(A):
    def rec(A,Q):
        if len(A)==8:
            z=tuple(Fraction(-v[8],v[j]) for j,v in sorted(A))+(1,)
            if all(dot(v,z)>=0 for v in facets):
                yield tuple(tuple(dot(coord(j,i),z) for i in range(3))
                            for j in range(7))
            return
        if len(Q)+len(A)<8:
            return
        for i,v in enumerate(Q):
            B=append(A,v)
            if B and len(B)>len(A):
                yield from rec(B,Q[i+1:])
    return tuple(sorted(set(rec(A,facets))))

@lru_cache(None)
def orders(I):
    groups=[[j for j in range(7) if I[j]==a] for a in range(6)]
    return tuple(tuple(j for w in g for j in w)
                 for g in product(*map(permutations,groups)))

def canonical(I,V):
    if any(I[i]==I[j] and all(v[i]==v[j] for v in V)
           for i,j in combinations(range(7),2)):
        return None
    J=tuple((0,2,1,3,5,4)[i] for i in I)
    W=tuple(tuple((x,z,y) for x,y,z in v) for v in V)
    return tuple(sorted(I)),min(tuple(sorted(tuple(v[k] for k in ix) for v in B))
                                for H,B in ((I,V),(J,W)) for ix in orders(H))

def all_cases():
    spaces=set()
    for line in sys.stdin:
        if line.strip()=='complete':
            break
        r,p,*data=line.split()
        I=tuple(map(int,p))
        assert tuple(sorted(I)) in patterns
        a=tuple(map(int,data))
        assert len(a)==81
        A=tuple((i,a[i*9:i*9+9]) for i in range(8) if a[i*10])
        assert len(A)==int(r)
        for i in range(9):
            assert (i,a[i*9:i*9+9]) in A or not any(a[i*9:i*9+9])
        for i,v in A:
            assert v[i]>0 and all(not v[j] for j,u in A if j!=i)
        spaces.add((I,A))
    else:
        raise ValueError('Incomplete input')
    assert not sys.stdin.read() and len(spaces)==300
    polytopes=set()
    for I,A in spaces:
        V=vertices(A)
        if V:
            polytopes.add(canonical(I,V))
    polytopes.discard(None)
    assert len(polytopes)==91
    cases=set()
    for I,V in polytopes:
        faces={V}
        for j in range(7):
            for i in range(3):
                faces|={tuple(v for v in W if v[j][i]==0) for W in faces}
        for W in faces:
            if W:
                cases.add(canonical(I,W))
    cases.discard(None)
    assert len(cases)==410
    print('Linear spaces',len(spaces),'polytopes',len(polytopes),'faces',len(cases))
    return sorted(cases,key=lambda x:(len(x[1]),x))

def minus(v):
    return tuple(-a for a in v)

def normalize(v):
    d = gcd(*v)
    assert d
    return tuple(a//d for a in v)

def reverse(row):
    v,eq = row
    return minus(v),not eq

def dot(v,w):
    return sum(a*b for a,b in zip(v,w))

def support(generators):
    return reduce(or_,(mask for v,mask in generators),0)

class Cone:
    """Generators also remember which preceding inequalities are strict on them."""
    def __init__(self,G,m,strict):
        self.G = G
        self.m = m
        self.strict = strict
        self.status = {}

    def classify(self,row):
        if row in self.status:
            return self.status[row]
        v,eq = row
        p = n = False
        mask = 0
        for z,bits in self.G:
            a = dot(z,v)
            if a>0:
                p=True
            elif a<0:
                n=True
            else:
                mask |= bits
        if mask & self.strict == self.strict:
            if eq:
                p=True
            else:
                n=True
        assert p or n
        result = int(p)-int(n)
        self.status[row] = result
        self.status[reverse(row)] = -result
        return result

    def add(self,row):
        v,eq = row
        P,N = [],[]
        H = {}
        flag = 1 << self.m
        for z,b in self.G:
            a = dot(z,v)
            if a>0:
                H[b|flag] = z
                P.append((z,b,a))
            elif a<0:
                N.append((z,b,-a))
            else:
                H[b] = z
        for x,b,u in P:
            for y,c,w in N:
                if b|c not in H:
                    H[b|c] = normalize(tuple(a*w+d*u for a,d in zip(x,y)))
        G = []
        for b in sorted(H,key=int.bit_count):
            if not any((c&b)==c for _,c in G):
                G.append((H[b],b))
        strict = self.strict | (0 if eq else flag)
        if support(G) & strict != strict:
            return None
        return Cone(G,self.m+1,strict)

def covered(C,conditions):
    """Each condition is a forbidden simultaneous sign pattern."""
    if C is None:
        return True
    pending = []
    for rows in conditions:
        left = []
        for row in rows:
            x=C.classify(row)
            if x<0:
                break
            if x==0:
                left.append(row)
        else:
            if not left:
                return True
            pending.append(left)
    if not pending:
        return False
    pending.sort(key=len)
    first,*rest = pending
    for i,row in enumerate(first):
        if not covered(C.add(reverse(row)),rest):
            return False
        if i+1<len(first):
            C=C.add(row)
            if C is None:
                break
    return True

def cover(n,conditions):
    G=[(tuple(int(j==i) for j in range(n)),1<<i) for i in range(n)]
    return covered(Cone(G,n,(1<<n)-1),conditions)

def logical(clauses, proof):
    """Every learned clause must follow by reverse unit propagation."""
    occurrence = {}
    units = []

    def add(clause):
        c=tuple(dict.fromkeys(clause))
        assert c and all(type(x)==int and x for x in c)
        if len(c)==1:
            units.append(c[0])
        else:
            for x in c:
                occurrence.setdefault(x,[]).append(c)

    def conflict(to_prove):
        todo = units+[-x for x in to_prove]
        seen = set()
        while todo:
            x = todo.pop()
            if x in seen:
                continue
            if -x in seen:
                return True
            seen.add(x)
            for c in occurrence.get(-x,()):
                last = 0
                for y in c:
                    if y in seen:
                        break
                    if -y not in seen:
                        if last:
                            break
                        last=y
                else:
                    if not last:
                        return True
                    todo.append(last)
        return False

    for c in clauses:
        add(c)
    for c in proof:
        assert conflict(c)
        add(c)
    return conflict(())

class Local:
    def __init__(self,I,V):
        self.n = len(V)+1
        H=24*lcm(*(a.denominator for v in V for t in v for a in t))
        self.side=(H,)*self.n
        self.t=[tuple(tuple(int(H*v[j][i]) for v in V)+(0,) for i in range(3))
                for j in range(7)]
        self.inv=[tuple(p3[k].index(i) for i in range(3)) for k in I]

    def verify(self,rows,samples,proof):
        clauses=[(1,)]
        keys={}
        def index(key):
            if key not in keys:
                keys[key]=len(keys)+2
            return keys[key]
        def atom(v,eq):
            if not any(v):
                return 1 if eq else -1
            if min(v)>=0:
                return 1
            if max(v)<=0:
                return -1
            u=normalize(v)
            if next(a for a in u if a)<0:
                return -index(('sign',minus(u),not eq))
            return index(('sign',u,eq))
        for v,eq in rows:
            clauses.append((atom(v,eq),))
        for test in samples:
            assert len(test)==2*self.n+1 and all(type(u)==int for u in test)
            a,b=tuple(test[:self.n]),tuple(test[self.n:-1])
            c=tuple(N-x-y for N,x,y in zip(self.side,a,b))
            X=(a,b,c)
            assert 0<=test[-1]<6
            e=p3[test[-1]]
            at_least=[-atom(v,k!=0) for v,k in zip(X,e)]
            hits=[]
            for t,q in zip(self.t,self.inv):
                Y=tuple(tuple(x-y for x,y in zip(X[j],t[j])) for j in q)
                f=tuple(e[j] for j in q)
                h=index(('point',Y,f))
                hits.append(h)
                for v,k in zip(Y,f):
                    clauses.append((-h,atom(v,k!=0)))
            clauses.append(tuple(at_least+hits))
            clauses.extend((-u,-v) for u,v in combinations(hits,2))
        assert logical(clauses,proof)

    def check(self,records):
        conditions=[]
        total=0
        for signs,tests,proof in records:
            assert all(len(r)==self.n+1 and all(type(a)==int for a in r)
                       and r[-1] in (0,1) for r in signs)
            rows=tuple((tuple(r[:-1]),bool(r[-1])) for r in signs)
            conditions.append(rows)
            self.verify(rows,tests,proof)
            total+=len(tests)
        assert cover(self.n,conditions)
        return total

def main():
    count=points=learned=0
    path=Path(__file__).with_name('d3_witness.jsonl')
    cases=all_cases()
    with path.open() as f:
        for I,V in cases:
            records=json.loads(next(f))
            count+=len(records)
            points+=Local(I,V).check(records)
            learned+=sum(len(proof) for rows,samples,proof in records)
        assert not f.read()
    assert (count,points,learned)==(1737,13593,1598)
    print('Sign patterns',count,'test points',points,'learned clauses',learned)
    print('All D3 profiles excluded.')

if __name__=='__main__':
    main()
