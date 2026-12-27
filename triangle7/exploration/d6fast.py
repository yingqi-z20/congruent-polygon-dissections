from d6coincide import *
from operator import mul
import d6local
def ydot(x,y):return sum(map(mul,x,y))
d6local.dot=ydot
class Fast(Better):
 def __init__(self,p):
  super().__init__(p)
  self.model_cache=None
  self.memo={}
  self.cut=[]
  self.seen={}
  self.edges()
 def model(self):
  m=self.g.model()
  a=[m.eval(x,model_completion=True) for x in self.A]
  a=[F(x.numerator_as_long(),x.denominator_as_long()) for x in a]
  d=lcm(*(x.denominator for x in a))
  self.current=tuple(int(d*x) for x in a)
  self.values={}
 def ls(self,i):
  if i not in self.memo:self.memo[i]=super().ls(i)
  return self.memo[i]
 def edges(self):
  H=self.H
  M=list(map(self.form,self.M))
  w=self.form(self.W);d=self.form(self.D)
  t=self.Tz
  if self.cls==1:
   for j in range(3,7):
    for i in range(3):
     self.g.add(z3.Or(t[j][i]!=H-(w if self.sign[j]>0 else d),M[self.P[j][i]]!=(w if self.sign[j]>0 else d)))
   for i in range(3):
    if i not in self.full:self.g.add(z3.Real(f'e{i}')>0)
  for i in range(3):
   k,l=(i+1)%3,(i+2)%3
   E=[]
   for j in range(7):
    q=self.P[j]
    z=z3.Real(f'e{q[i]+3*(self.sign[j]<0)}')
    B=t[j][k]+(w if self.sign[j]>0 else d)-M[q[l]]
    C=t[j][k]+M[q[k]]
    E.append((z3.And(t[j][i]==0,z>0),B,C))
   for j,(active,B,C) in enumerate(E):
    self.g.add(z3.Implies(z3.And(active,C<H),z3.Or([z3.And(a,b<=C,c>C) for r,(a,b,c) in enumerate(E) if j!=r])))
 def sat(self,use):
  A=[2*a if self.value(a) else -2*a for a in use]
  s=self.s
  if s.solve(assumptions=A):return None
  B=s.get_core() or []
  if len(B)>20:
   for i in list(B):
    if i in B and not s.solve(assumptions=[a for a in B if a!=i]):B=s.get_core() or []
  return tuple(a//2 for a in B)
