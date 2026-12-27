from hull import *
def shift(x,k):
 return tuple(x[(i-k)%3] for i in range(3))
def add(x,y):return tuple(a+b for a,b in zip(x,y))

class Axis(Hull):
 def tighten(self):
  g=self.g
  N,A,X,U,Y,V=self.z
  h=z3.Real('h')
  h0=z3.If(3*h<=1,h,Z(F(1,3)))
  motions=[(self.U[0],X,U),(self.U[1],Y,V)]
  for i,x,u in motions:
   a,b=add(N,x),add(A,u)
   if i==0:
    g.add(z3.Or(u[2]<=x[2],3*x[1]>=1))
   if i==1:
    z=b[0]-x[1]
    g.add(z3.Or(z<=0,z3.And(z>=h0,z>=-A[2])))
   if i==2:
    z=b[1]-a[0]
    g.add(z3.Or(z>=0,z<=-h0))
   # if h<1/3, b2<x1 and b1>x2
   g.add(z3.Implies(3*h<1,z3.And(b[2]<x[1],b[1]>x[2])))
   for j in range(3):
    # x is shifted apex. its 3 rotations must all be in B
    choices=[]
    for k,(v,y,w) in enumerate(motions):
     for s in (0,1):
      theta=((-j if s else j)-v)%3
      z=shift(b if s else a,theta);r=shift(a if s else b,-theta)
      p=tuple(z[l]-y[l] for l in range(3)); q=tuple(r[l]-w[l]for l in range(3))
      # P constraints
      must=[p[0]>=h,p[1]>=0,p[2]>=0]
      must.extend(q[l]+m[l]>=0 for l in range(3)for m in (U,V))
      choices.append(z3.And(*must))
      if j==i and (s or v!=i or y is not x):
       # check forced relative interior of P
       g.add(z3.Or(p[0]<=0,p[1]<=0,p[2]<=0,p[1]>=h,p[2]>=h,z3.And([q[l]>=0 for l in range(3)])))
    g.add(z3.Or(choices))
class Orbit(Axis):
 def __init__(self,u,v):
  super().__init__(u,v)
  self.orbit={}
  self.initcuts=0
 def sat(self,use):
  A=[2*a if self.value(a) else -2*a for a in use]
  s=self.s
  if s.solve(assumptions=A):return None
  B=s.get_core() or []
  for i in list(B):
   if i in B and not s.solve(assumptions=[a for a in B if a!=i]):B=s.get_core() or []
  B=tuple(a//2 for a in B)
  self.cut.append(B)
  return B
 def all(self,t):
  if t not in self.orbit:
   use=set(); Y=set()
   k=t[1][0]; r=t[1][1]
   T=[orient(t,j,s) for j in range(3) for s in [0,1]]
   for z in T:
    U,W=self.target(z);use.update(U);Y.update(W)
   for z in T:self.orbit[z]=use,Y
  return self.orbit[t]
 def grow_orbits(self,start,depth,cap):
  frontier=start;used=set();vis=set();covered=set()
  for i in range(depth):
   N=set()
   for x in frontier:
    K,Y=self.all(x)
    if id(K) in covered:continue
    covered.add(id(K))
    used.update(K)
    for y in Y:
     if y in vis:continue
     vis.add(y)
     if all(self.value(t)for t in self.Y[y][1]):
      N.update(self.direct(y,j)for j in (0,3,4))
    if len(covered)>=cap:break
   B=self.sat(used)
   if B is not None:return B
   if not N or len(covered)>=cap:break
   frontier=N
  return None
 def run2(self,L):
  for j in range(L):
   if self.g.check()==z3.unsat:return 'done',j,self.phasecounts
   self.model()
   for k in range(4):
    if k==0:B=self.grow_orbits({(a,(0,0,1))},3,500)
    if k==1:B=self.grow_orbits({(a,(0,1,1)),(empty,(0,0,1))},3,500)
    if k==2:B=self.grow_orbits({(a,(0,0,1))},5,1500)
    if k==3:B=self.grow_orbits(self.origins(True),3,2500)
    if B is not None:break
   self.phasecounts[k]+=1
   if j%10==0:print('try',j,k,self.current,len(B) if B else None,len(self.X),len(self.Y),len(self.used),flush=True)
   if B is None:return 'open',j,self.phasecounts,self.current
   self.g.add(z3.Or([self.ls(-a)for a in B]))
  return 'limit',j,self.phasecounts,self.current
