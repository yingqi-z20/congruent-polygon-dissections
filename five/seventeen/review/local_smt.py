"""A second encoding of sections 2, 4–7 of 缩减.md. Requires z3-solver.

Write primitive row equations into SMT-LIB. No original C++ headers,
precomputed domains, search results or Farey partition are read.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd
import z3


def disk(n):
    return [(i,k) for i in range(-n,n+1) for k in range(-n,n+1)
            if abs(i+k)<=n]


def num(n):
    return str(n) if n>=0 else f'(- {-n})'


def linear(i,k):
    return f'(- (* {num(i)} a) (* {num(k)} b))'


def signed(x,n):
    return (x+n//2)%n-n//2


class Test:
    def __init__(self,r,relation=None):
        self.r = r
        self.var = {}
        self.pred = []
        self.relation = relation
        self.real = ['a','b','t','right','left']
        self.require(self.sym('L',0,0))
        # Each L in the inner disc is equal to both sums. Requiring the
        # terms to imply L on the outer two layers is sufficient there.
        for i,k in disk(r+2):
            L = self.sym('L',i,k)
            for terms in [[('P',i-1,k),('P',i,k-1),('M',i,k)],
                          [('M',i+1,k),('M',i,k+1),('P',i,k)]]:
                vs = [self.sym(x,j,l) for x,j,l in terms
                      if max(abs(j),abs(l),abs(j+l))<=r+1]
                for v in vs:
                    self.require(f'(=> {v} {L})')
                for a,b in combinations(vs,2):
                    self.require(f'(or (not {a}) (not {b}))')
                if max(abs(i),abs(k),abs(i+k))<=r:
                    assert len(vs)==3
                    self.require(f'(=> {L} (or {" ".join(vs)}))')

    def sym(self,name,i,k):
        key = (name,i,k) if self.relation is None else (name,i-self.relation*k)
        return self.var.setdefault(key,'v'+str(len(self.var)))

    def require(self,s):
        self.pred.append(f'(assert {s})')

    def ban(self,*key):
        self.require(f'(not {self.sym(*key)})')

    def check(self,*tag,expect=z3.unsat):
        lines = [f'(declare-const {v} Bool)' for v in self.var.values()]
        lines += [f'(declare-const {v} Real)' for v in self.real]
        solver = z3.SolverFor('QF_LRA')
        solver.from_string('\n'.join(lines+self.pred))
        answer = solver.check()
        if answer!=expect:
            if answer==z3.sat:
                print([(x,solver.model()[z3.Real(x)]) for x in self.real])
            raise ValueError(tag,answer)
        print(*tag,answer,flush=True)


def angle(j,A,B,T,pair=False):
    # No normalization. a,b,t are the two angular errors and the direction error.
    line = (A,B)==(3,4)
    task = Test(18 if pair else 14, 7 if line and pair else None)
    task.require('(and (distinct a 0) (distinct b 0))')
    if line:
        task.require('(and (> a 0) (> b 0))')
        task.require('(= (* 7 a) b)' if pair else '(distinct (* 7 a) b)')
    if j==0 and (A,B)==(2,6):
        task.require('(and (< a 0) (< b 0))')
    if pair:
        task.require('(and (> left 0) (> right 0))')
    # A genuine rational relation i*a=k*b implies 6 | (i-k).
    for i,k in disk(2*(task.r+2)):
        if i>0 and k and gcd(i,k)==1 and (i-k)%6:
            task.require(f'(distinct {linear(i,k)} 0)')
    for i,k in disk(task.r+2):
        u = task.sym('L',i,k)
        label = signed(A*i-B*k,17)
        err = linear(i,k)
        if label==0:
            task.require(f'(=> {u} (= {err} 0))')
        if j==0 and abs(label)==1:
            task.require(f'(=> {u} (>= (* {num(label)} {err}) 0))')
        if j==1 and label==1:
            task.ban('L',i,k)
        if j==1 and label==2:
            task.require(f'(=> {u} (>= {err} 0))')
    for i,k in disk(task.r+1):
        for name,e in (('P',1),('M',-1)):
            w = signed(e*(2*(A*i-B*k)-j)-T,34)
            if abs(w)<7:
                task.ban(name,i,k)
            if abs(w)==7:
                u = task.sym(name,i,k)
                v = f'(* {num(w//7)} (- (* {num(e)} {linear(i,k)}) t))'
                # All positive errors at this end fit between m and 2m.
                m = 'right' if w>0 else 'left'
                cond = f'(and (>= {v} {m}) (< {v} (* 2 {m})))' if pair else f'(> {v} 0)'
                task.require(f'(=> {u} {cond})')
    task.check('pair' if pair else 'ratio',j,A,B,T)


def chain(J,T,label,side,step):
    task = Test(8)
    var = 'M' if label==8 else 'P'
    if label:
        task.require(task.sym(var,0,0))
    if step:
        task.ban(var,2*step,step)
    for i,k in disk(10):
        l = signed(label+4*i-8*k,17)
        if (l==0 and side or J and (l==1 or l==2 and side<0)
                or not J and abs(l)==1 and side*l<0):
            task.ban('L',i,k)
        for name,e in (('P',1),('M',-1)):
            w = signed(e*(2*l-J)-T,34)
            forbidden = abs(w)<7 or abs(w)==7 and w*side*e<0
            if not label and ((l==8 and e<0) or (not J and l==-8 and e>0)):
                forbidden = True
            if forbidden:
                task.ban(name,i,k)
    task.check('chain',J,T,label,side,step)


def box(line,direction):
    task = Test(12 if line else 10,7 if line else None)
    # Closed hull for directions, relative interior for a,b.
    def values(i,k):
        if line:
            return [z*(i-7*k) for z in (Q(1),Q(503,500))]
        return [i*a-k*b for a in (Q(1),Q(21,20)) for b in (Q(17,2),Q(341,40))]
    for i,k in disk(task.r+2):
        vals = values(i,k)
        L,H = min(vals),max(vals)
        mid = (H+L)/2
        n = 17*round(mid/17)
        lo,hi = (n-1,n+1) if direction else (n,n+2)
        if L!=H and lo<=L and H<=hi and not L<n<H:
            task.ban('L',i,k)
        if L==H and lo<L<hi and L!=n:
            task.ban('L',i,k)
    if direction:
        width = 4 if line else Q(7,2)
        times = [direction*f for f in (Q(1,10),Q(53,100))] if line else [Q(7,20),Q(51,100)]
        for i,k in disk(task.r+1):
            for name,e in (('P',1),('M',-1)):
                vals = [e*x-y for x in values(i,k) for y in times]
                n = 17*round(vals[0]/17)
                if all(abs(x-n)<=width for x in vals):
                    task.ban(name,i,k)
    task.check('line' if line else 'rectangle',direction)


if __name__ == '__main__':
    print('Z3',z3.get_version_string())
    for fold in (None,7):
        Test(8,fold).check('control',fold,expect=z3.sat)
    box(False,1)
    for sign in (0,1,-1):
        box(True,sign)
    for j,t in ((0,3),(1,2),(1,4)):
        for label in ([8] if j else [8,9]):
            chain(j,t,label,1 if label==8 else -1,0)
            for step in (-1,1):
                chain(j,t,label,0,step)
        chain(j,t,0,0,0)
    for params in [(0,3,4,29),(0,2,6,31),(0,2,6,33),(1,3,5,30),
                   (1,3,5,32),(1,2,6,32),(1,2,6,0)]:
        angle(*params)
    for b in (4,5):
        angle(0,3,b,21+2*b,True)
    print('verified 28 contradictions')
