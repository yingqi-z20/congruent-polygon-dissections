from d6local import *
from functools import lru_cache
class Engine(Setup):
 def __init__(self,p):
  super().__init__(p)
  self.s=SAT(name='g4')
  self.X={};self.Y={};self.used=set();self.children={}
  self.start=self.origins(0)
  self.phasecounts=Counter()
 def close(self):
  self.s.delete()
 def target(self,x):
  if x in self.X:return self.X[x]
  r=[];K=set();Y=[];s=self.s
  for j in range(7):
   y=self.back(x,j)
   if y not in self.Y:
    q=2*len(self.Y)+1
    L=self.lit(y,True)
    self.Y[y]=q,L
    if -1 in L:s.add_clause([-q])
    else:
     for a in L:
      if a!=1:s.add_clause([-q,2*a])
   q,L=self.Y[y]
   r.append(q)
   if -1 not in L:
    K.update(abs(a) for a in L if abs(a)>1)
    Y.append(y)
  L=self.lit(x)
  K.update(abs(a) for a in L if abs(a)>1)
  if -1 not in L:s.add_clause([-2*b for b in L if b!=1]+r)
  for a,b in combinations(r,2):s.add_clause([-a,-b])
  self.X[x]=K,Y
  self.used.update(K)
  return K,Y
 def sat(self,use):
  A=[2*a if self.value(a) else -2*a for a in use]
  s=self.s
  if s.solve(assumptions=A):return None
  B=s.get_core() or []
  for i in list(B):
   if i in B and not s.solve(assumptions=[a for a in B if a!=i]):B=s.get_core() or []
  return tuple(a//2 for a in B)
 def grow(self,start,depth=3,cap=2000):
  H=set();use=set();Y=set()
  for i in range(depth):
   todo=start-H
   H.update(todo)
   if not todo:break
   if len(H)>cap:break
   start=set()
   for x in todo:
    k,yy=self.target(x);use.update(k)
    if i+1==depth:continue
    for y in yy:
     if y in Y:continue
     Y.add(y)
     if all(self.value(a) for a in self.Y[y][1]):
      if y not in self.children:self.children[y]=[self.direct(y,j) for j in range(7)]
      start.update(self.children[y])
   B=self.sat(use)
   if B is not None:return B
  return None
 def corners2(self):
  O=set();Z=zeros(self.n)
  for p in P:
   e=tuple((-1,2,3)[k] for k in p)
   i,j,k=[p.index(v) for v in range(3)]
   starts=[[Z]+[self.T[q][r] for q in range(7)]+[plus(self.T[q][r],self.M[self.P[q][r]]) for q in range(7)] for r in (j,k)]
   for y,z in product(*starts):
    v=[Z]*3;v[j]=y;v[k]=z;v[i]=sub(sub(self.N,y),z)
    a=tuple(v),e
    if all(self.value(t) for t in self.lit(a)):O.add(a)
  return O
 def run(self,limit=150,cap=3000,verbose=False):
  for j in range(limit):
   if self.g.check()==z3.unsat:return 'done',j,self.phasecounts
   self.model()
   for stage in range(4):
    if stage==0:B=self.grow(self.start,3,cap)
    elif stage==1:B=self.grow(self.origins(True),2,cap)
    elif stage==2:B=self.grow(self.corners2(),2,cap)
    else:B=self.grow(self.start,4,cap*5)
    if B is not None:break
   if verbose:print(j,stage,self.current,B,len(self.X),len(self.Y),len(self.used),flush=True)
   if B is None:return 'open',j,self.phasecounts,self.current
   self.phasecounts[stage]+=1
   self.g.add(z3.Or([self.ls(-a) for a in B]))
  return 'limit',limit,self.phasecounts,self.current
