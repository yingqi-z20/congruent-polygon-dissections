from d6fast import *
from functools import lru_cache
# basis list a, Sa, d, Sd, e, Se; each x+y omega
H=6
def vec(i):return scale(unit(2*i,12),H)
a,b,d,D,e,E=map(vec,range(6))
empty=zeros(12)
@lru_cache(None)
def rot(x,i):
 if not i%3:return x
 if i%3==1:return tuple(u for j in range(0,12,2) for u in (-x[j+1],x[j]-x[j+1]))
 return tuple(u for j in range(0,12,2) for u in (x[j+1]-x[j],-x[j]))
@lru_cache(None)
def mirror(x):
 return tuple(u for i in range(0,12,2)for j in [i^2] for u in (x[j]-x[j+1],-x[j+1]))
def orient(t,i,h):
 x,q=t
 if h:
    x=mirror(x); q=(-q[0]%3,q[1]^1,q[2])
 x=rot(x,i)
 return x,((q[0]+i)%3,q[1],q[2])
def move(t,i,h,u):
 x,q=orient(t,i,h)
 return plus(x,u),q

class Tilt(Fast):
 def __init__(self,u,v):
  self.g=z3.SolverFor('QF_LRA')
  self.U=(u,v)
  self.a=[(0,0,empty),(1,0,empty),(2,0,empty),(u,0,rot(d,u)),(v,0,rot(e,v)),(-u,1,rot(D,-u)),(-v,1,rot(E,-v))]
  self.backa=[(-i if not h else i,h,neg(rot(t,-i)) if not h else neg(rot(mirror(t),i)))for i,h,t in self.a]
  self.n=n=11
  self.A=[z3.Real(f'z{i}')for i in range(n)]
  N=self.N=unit(0,n);Z=zeros(n)
  self.V=[(N,Z,Z),(sub(sub(N,unit(1,n)),unit(2,n)),unit(1,n),unit(2,n))]
  for j in [3,5,7,9]:self.V.append((neg(plus(unit(j,n),unit(j+1,n))),unit(j,n),unit(j+1,n)))
  self.cache={};self.atoms={};self.affine={};self.forms={};self.values={};self.memo={}
  self.s=SAT(name='g4')
  self.X={};self.Y={};self.used=set();self.children={}
  self.phasecounts=Counter();self.cut=[];self.fuse={}
  self.start=self.origins(False)
  self.base()
 def base(self):
  g=self.g
  v=[tuple(map(self.form,z))for z in self.V]
  _,A,X,U,Y,V=v
  self.z=v
  g.add(self.A[0]==1,A[0]<1,3*A[0]>2,3*A[2]>-1,A[2]<0,A[1]>0,3*A[1]<2)
  # circle quadratic relaxation
  g.add(A[1]<-2*A[2], A[1]>-A[2])
  for x,u in [(X,U),(Y,V)]:
   g.add(x[0]<0,8*x[0]>-5,x[1]>=0,x[2]>=0)
   for i in range(3):g.add(A[i]+u[i]>=0,A[i]+u[i]<1)
   # d'_i=(q_(i+1)-q_i)*d_1+(q_(i+2)-q_i)*d_2
   # theta endpoint (0,60) weights [t_01,t_02,t_12]=(0,1),(1,1.1547),(0,1)
   g.add(-u[0]>x[2],-u[0]<x[1]+6*x[2]/5)
   g.add(-x[1]<u[1],u[1]<x[2])
   g.add(u[2]>x[1],u[2]<6*x[1]/5+x[2])
   g.add(8*u[2]<-5*(A[0]-A[2])+10*(A[0]-A[2])) # d'_2<=h*(A0-A2)
   g.add(-8*u[0]<5*(A[0]-A[2]))
   for i in range(3):
    # linear McCormick
    p=A[(i+1)%3]-A[i];q=A[(i+2)%3]-A[i]
    g.add(8*u[i] <= 5*z3.If(p>q,z3.If(p>0,p,0),z3.If(q>0,q,0)))
    g.add(8*u[i] >= 5*z3.If(p<q,z3.If(p<0,p,0),z3.If(q<0,q,0)))
  # sort if same orientation
  if self.U[0]==self.U[1]:g.add(z3.Or(X[0]<Y[0],z3.And(X[0]==Y[0],X[1]<Y[1])))
  # centroid C and SC
  C=[z3.Real('c'+str(i))for i in range(3)]
  F=[z3.Real('f'+str(i))for i in range(3)]
  g.add(z3.Sum(C)==1,z3.Sum(F)==1)
  for i in range(3):
   g.add(28*C[i]>1)
   for x,u in [(X,U),(Y,V)]:g.add(28*(C[i]+x[i])>1,28*(F[i]+u[i])>1)
   j,k=self.U
   g.add(3*(C[(i-j)%3]+X[(i-j)%3]+F[(i+j)%3]+U[(i+j)%3]+C[(i-k)%3]+Y[(i-k)%3]+F[(i+k)%3]+V[(i+k)%3])==4)
 @lru_cache(None)
 def forms3(self,x):
  c=(H-sum(x[:4]))
  return tuple(total([scale(self.N,c)]+[scale(self.V[k//2][(i-k%2)%3],3*z) for k,z in enumerate(x)if z])for i in range(3))
 def lit(self,t,inverse=False):
  if inverse:
   L=[]
   for j in (0,3,4,5,6):L.extend(self.lit(self.direct(t,j)))
   return tuple(L)
  x,(i,h,k)=t
  return tuple(self.atom(v,(j==i)^k)for j,v in enumerate(self.forms3(x)))
 def direct(self,y,j):return move(y,*self.a[j])
 def back(self,x,j):return move(x,*self.backa[j])
 def origins(self,many):
  O=set()
  for i in range(3):
   for h in range(2):
    O.add((rot(a,i),(i,h,1)))
    if many:
     for z in (b,empty,neg(d),neg(e),plus(a,d),plus(a,e)):
      for j in range(3):
       for k in range(2):
        x=(rot(z,i),(j,h,k))
        if all(self.value(t) for t in self.lit(x)):O.add(x)
  return O
 def effects(self,t):
   x,e=t
   return tuple(dot(v,self.current) for v in self.forms3(x)),e
 def merge(self,y,z):
  key=tuple(sorted((y,z)))
  if key in self.fuse:return self.fuse[key]
  u,r=y;v,t=z
  assert r==t
  a,b=self.Y[y][0],self.Y[z][0]
  L=[]
  U,V=self.forms3(u),self.forms3(v)
  for i in range(2):
   w=sub(U[i],V[i])
   if any(w):L.extend((self.atom(w,True),self.atom(neg(w),True)))
  assert -1 not in L
  self.s.add_clause([-2*i for i in L]+[a,-b]);self.s.add_clause([-2*i for i in L]+[b,-a])
  M=set(abs(a) for a in L)
  self.fuse[key]=M
  return M
 def run(self,limit=400,cap=3000,verbose=False):
  for j in range(limit):
   if self.g.check()==z3.unsat:return 'done',j,self.phasecounts
   self.model()
   for stage in range(6):
    if stage==0:B=self.grow(self.start,2,cap)
    elif stage==1:B=self.grow(self.start,3,cap)
    elif stage==2:B=self.grow2(self.start,6,cap)
    elif stage==3:B=self.grow2(self.origins(True),2,cap*2)
    elif stage==4:B=self.grow2(self.start,12,cap*5)
    else:B=self.grow(self.start,4,cap*5)
    if B is not None:break
   if verbose or j%20==0:print(j,stage,self.current,B,len(self.X),len(self.Y),len(self.used),flush=True)
   if B is None:return 'open',j,self.phasecounts,self.current
   self.phasecounts[stage]+=1
   self.g.add(z3.Or([self.ls(-a) for a in B]))
  return 'limit',limit,self.phasecounts,self.current
