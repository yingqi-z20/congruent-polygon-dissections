from d6patterns import *
from itertools import combinations
import z3
from pysat.solvers import Solver as SAT
from math import gcd,lcm,isqrt
from fractions import Fraction as F
from time import perf_counter
from pathlib import Path
from sys import argv
def neg(x):return tuple(-a for a in x)
def scale(x,k):return tuple(k*a for a in x)
def plus(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def total(x):return tuple(map(sum,zip(*x)))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def norm(v):
 g=gcd(*v)
 return tuple(x//g for x in v) if g>1 else v
def zeros(n):return (0,)*n
def unit(j,n):return tuple(int(i==j) for i in range(n))
def leftnull(p,weighted):
 A=[[sum((1 if weighted else signed(g)) for g in p if P[g%6][i]==k) for i in range(3)] for k in range(3)]
 H=next(((x-z,y-z) for x,y,z in A if x!=z or y!=z),None)
 if H is None:
  return [(1,-1,0),(0,1,-1)]
 a,b=H
 h=norm((b,-a,a-b))
 return [h] if all(dot(v,h)==0 for v in A) else []
class Setup:
 def __init__(self,p):
  self.p=p
  self.g=z3.SolverFor('QF_LRA')
  self.B={}
  self.P=[P[u%6] for u in p]
  self.Q=[tuple(P[u%6].index(i) for i in range(3)) for u in p]
  self.sign=[signed(u) for u in p]
  self.cls=classify(p)
  self.full={P[g%6][i] for i,g in enumerate(p[:3])}
  if self.cls==0:assert len(self.full)==1
  self.n=n=13
  self.A=[z3.Real(f'z{i}') for i in range(n)]
  N,W=unit(0,n),unit(1,n)
  Z=zeros(n)
  M=[W if i in self.full else unit(2+i,n) for i in range(3)]
  for i in self.full:self.g.add(self.A[2+i]==0)
  if self.cls==0:
   j,k=[i for i in range(3) if i not in self.full]
   M[k]=sub(W,M[j]);self.g.add(self.A[2+k]==0)
  D=sub(total(M),W)
  L=sub(N,W);R=sub(N,D)
  T=[];B=[]
  for j,q in enumerate(self.P):
   d=L if self.sign[j]>0 else R
   if j<3:t=tuple(d if i==j else Z for i in range(3))
   else:
    x,y=unit(2*j-1,n),unit(2*j,n)
    t=x,y,sub(sub(d,x),y)
   T.append(t)
   B.append(tuple(t[i] if self.sign[j]>0 else plus(t[i],M[q[i]]) for i in range(3)))
  # exact affine equations modulo the two null-vector laws
  for mode in (False,True):
   for h in leftnull(p,mode):
    v=total(scale(B[j][i],h[i]*(self.sign[j] if mode else 1)) for j in range(7) for i in range(3))
    self.addrow(v)
  self.H=24*lcm(*(row[j] for j,row in self.B.items()))
  self.N=self.reduce(N)
  self.W=self.reduce(W)
  self.D=self.reduce(D)
  self.M=tuple(map(self.reduce,M))
  self.T=tuple(tuple(map(self.reduce,v)) for v in T)
  self.shift=tuple(tuple(map(self.reduce,v)) for v in B)
  self.cache={};self.atoms={};self.affine={};self.forms={}
  self.base()
 def addrow(self,v):
  if not any(v):return
  self.g.add(z3.Sum([a*x for a,x in zip(v,self.A) if a])==0)
  for j,r in self.B.items():
   if v[j]:v=norm(sub(scale(v,r[j]),scale(r,v[j])))
  if not any(v):return
  j=next(i for i,x in enumerate(v) if x)
  v=norm(v) if v[j]>0 else neg(norm(v))
  for k,r in self.B.items():
   if r[j]:self.B[k]=norm(sub(scale(r,v[j]),scale(v,r[j])))
  self.B[j]=v
 def reduce(self,v):
  u=scale(v,self.H)
  for j,r in self.B.items():
   if v[j]:u=sub(u,scale(r,v[j]*(self.H//r[j])))
  return u
 def form(self,v):
  if v not in self.forms:self.forms[v]=z3.Sum([a*x for a,x in zip(v,self.A) if a]) if any(v) else z3.RealVal(0)
  return self.forms[v]
 def base(self):
  g=self.g;H=self.H
  N=self.form(self.N);w=self.form(self.W);d=self.form(self.D)
  M=list(map(self.form,self.M))
  T=[list(map(self.form,v)) for v in self.T]
  B=[list(map(self.form,v)) for v in self.shift]
  self.Tz=T
  g.add(self.A[0]==1,w*8>3*H,d>=w,d<=H)
  for y in M:g.add(14*y>H,y<=w)
  for t in T:
   for a in t:g.add(a>=0)
  # centroid restrictions
  a=[z3.Real(f'a{i}') for i in range(3)]
  g.add(z3.Sum(a)==w)
  for i in range(3):
   g.add(28*a[i]>H,28*(M[i]-a[i])>H)
   g.add(3*z3.Sum([B[j][i]+self.sign[j]*a[self.P[j][i]] for j in range(7)])==7*H)
  for j,k in combinations(range(7),2):
   if self.p[j]!=self.p[k]:continue
   if j>=3:g.add(z3.Or(T[j][0]<T[k][0],z3.And(T[j][0]==T[k][0],T[j][1]<T[k][1])))
   else:g.add(z3.Or(T[j][0]!=T[k][0],T[j][1]!=T[k][1]))
  # outer edge measures
  E=[z3.Real(f'e{i}') for i in range(6)]
  for i,x in enumerate(E):g.add(x>=0,x<=(w if i>=3 else d)-M[i%3])
  for i in range(3):
   g.add(z3.Sum([z3.If(T[j][i]==0,E[self.P[j][i]+(3 if self.sign[j]<0 else 0)],0) for j in range(7)])==H)
  # supporting inequalities for w^2 - sum((w-M_i)^2) >= 1/7
  F=[i for i in range(3) if i not in self.full]
  if F:
   for u in product(range(5),repeat=len(F)):
    d2=16-sum(x*x for x in u)
    if d2<0:continue
    if not any(u):continue
    g.add(4*1000*w>=1000*z3.Sum([x*(w-M[i]) for x,i in zip(u,F)])+isqrt(1000000*d2//7)*H)
 def model(self):
  a=[self.g.model().eval(x,model_completion=True) for x in self.A]
  a=[F(x.numerator_as_long(),x.denominator_as_long()) for x in a]
  d=lcm(*(x.denominator for x in a))
  self.current=tuple(int(d*x) for x in a)
  self.values={}
 def atom(self,v,s):
  key=v,s
  if key in self.cache:return self.cache[key]
  if not any(v):c=1 if s else -1
  else:
   f=1 if next(x for x in v if x)>0 else -1
   t=(norm(v) if f>0 else norm(neg(v)),s if f>0 else not s)
   if t not in self.atoms:
    k=len(self.atoms)+2;self.atoms[t]=k;self.affine[k]=t
   c=f*self.atoms[t]
  self.cache[key]=c
  return c
 def lit(self,x,inverse=False):
  v,e=x
  a=tuple(self.atom(v[i],e[i]>0) for i in range(3))
  if inverse:a+=tuple(self.atom(sub(self.M[i],v[i]),e[i]<0) for i in range(3))
  return a
 def value(self,a):
  if abs(a)==1:return a>0
  if abs(a) not in self.values:
   v,s=self.affine[abs(a)]
   z=dot(v,self.current)
   self.values[abs(a)]=z>0 or z==0 and s
  return self.values[abs(a)]==(a>0)
 def ls(self,i):
  v,s=self.affine[abs(i)]
  if i<0:v,s=neg(v),not s
  z=self.form(v)
  return z>=0 if s else z>0
 def direct(self,y,j):
  p=self.P[j];t=self.shift[j];s=self.sign[j]
  v,e=y
  return tuple((plus if s>0 else sub)(t[i],v[p[i]]) for i in range(3)),tuple(s*e[k] for k in p)
 def back(self,x,j):
  q=self.Q[j];t=self.shift[j];s=self.sign[j]
  v,e=x
  return tuple((sub(v[k],t[k]) if s>0 else sub(t[k],v[k])) for k in q),tuple(s*e[k] for k in q)
 def origins(self,many):
  O=set();Z=zeros(self.n)
  for p in P:
   e=tuple((-1,2,3)[k] for k in p)
   i,j,k=[p.index(v) for v in range(3)]
   O.add((tuple(self.N if u==i else Z for u in range(3)),e))
   if many:
    for t,u in product(self.T,repeat=2):
     v=list(t);v[k]=u[k];v[i]=sub(sub(self.N,t[j]),u[k])
     if all(self.value(x) for x in self.lit((v,e))):O.add((tuple(v),e))
  return O
 def check(self,depth=3,many=False,cap=10000,shrink=1):
  Y={};X=set();frontier=self.origins(many)
  use=set()
  with SAT(name='g4') as s:
   for d in range(depth):
    h={}
    for x in frontier:
     if x in X:continue
     X.add(x)
     r=[]
     for j in range(7):
      y=self.back(x,j)
      if y not in Y:
       q=2*len(Y)+1;Y[y]=q
       L=self.lit(y,True)
       if -1 in L:s.add_clause([-q])
       else:
        for a in L:
         if a==1:continue
         s.add_clause([-q,2*a]);use.add(abs(a))
        if all(self.value(a) for a in L) and d<depth-1:
         for k in range(7):
          z=self.direct(y,k)
          if z not in X:h[z]=None
      r.append(Y[y])
     L=self.lit(x)
     assert all(self.value(a) for a in L)
     s.add_clause([-2*b for b in L if abs(b)!=1]+r)
     for a in L:
      if abs(a)>1:use.add(abs(a))
     for a,b in combinations(r,2):s.add_clause([-a,-b])
    A=[2*a if self.value(a) else -2*a for a in sorted(use)]
    if not s.solve(assumptions=A):
     B=s.get_core() or []
     if shrink:
      for i in list(B):
       if i in B and not s.solve(assumptions=[a for a in B if a!=i]):B=s.get_core() or []
     return d,tuple(a//2 for a in B),len(X)
    if not h or len(h)+len(X)>cap:break
    frontier=h
  return None,None,len(X)
 def run(self,limit=30,cap=1800,verbose=False):
  C=Counter()
  for j in range(limit):
   if self.g.check()==z3.unsat:return 'done',j,C
   self.model()
   for phase,(depth,many) in enumerate(((2,False),(3,False),(3,True),(4,True))):
    d,B,n=self.check(depth,many,cap)
    if d is not None:break
   if verbose:print(j,self.current,d,B,n,flush=True)
   if d is None:return 'open',j,n,C,self.current
   C[phase,d]+=1
   self.g.add(z3.Or([self.ls(-a) for a in B]))
  return 'limit',limit,C,self.current
