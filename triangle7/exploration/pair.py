from strong import *

class Engine(BetterOrbit):
 def __init__(self,i,j,alg=2):
  # first construct original forms, then pad 2 for h=min_P x0 and t=1−max_B x0
  super().__init__(i,j)
  self.g.set('arith.solver',alg)
  self.A.extend(z3.Reals('h t'))
  self.n=13
  self.N=self.N+(0,0)
  self.V=[tuple(v+(0,0) for v in u)for u in self.V]
  self.h=unit(11,self.n);self.t=unit(12,self.n)
  self.BD={};self.OB={};self.points=[];self.labels={};self.seq=0
  self.fix((a,(0,0,1)));self.fix((a,(0,1,1)))
  self.stats=Counter()
  self.fused={}
 def fix(self,t):
  self.s.add_clause([self.variable('P',t)])
 def variable(self,name,t):
  if name=='B':
    x,e=t
    k,h,j=e
    t=orient(t,k if h else -k,h)
  key=name,t
  if key not in self.labels:
    self.seq+=1;self.labels[key]=2*self.seq+1
  return self.labels[key]
 def scope(self,p,q,extra=0):
  self.slice(p,q,0)
  g=self.g
  h,t=self.A[-2:]
  N,A,X,U,Y,V=self.z
  g.add(t>0,t<=h,8*t<=3+Z(F(1,25)))
  # vertex cap reaches v and Sv; v,w in linear parts u,v
  M=[(self.U[0],X,U),(self.U[1],Y,V)]
  k0,k1=Z(kappa(q)),Z(kappa(p))
  # ratios on v,v' at any rotation for fixed p
  def rat(x,y):
   for j in range(3):
    u=x[(1-j)%3]-y[(1+j)%3]
    v=y[(2+j)%3]-x[(2-j)%3]
    g.add(z3.Or(z3.And(u>=Z(p)*v,u<=Z(q)*v),z3.And(u<=Z(p)*v,u>=Z(q)*v)))
  # S-projection sign of differences
  E1=[];center=[]
  for j,(i,x,u) in enumerate(M):
   _,y,w=M[1-j]
   E1.append(x[-i%3]+u[i]-y[-i%3]-w[i])
   rat(x,u)
   P,Q=add(N,x),add(A,u)
   # cap implies all x_i <=1−t
   g.add(t<=-x[0],Q[0]<=1-t,Q[1]<=1-t,Q[2]<=1-t)
   g.add(x[1]+2*t<=1,x[2]+2*t<=1)
   # |P|=1/7 implies centroid bounds
   C=[z3.Real('c'+str(k))for k in range(3)]
   W=[z3.Real('f'+str(k))for k in range(3)]
   for c in (C,add(C,x),add(W,u)):
    for z in c:g.add(4*z<3)
   # center assignment if h>1/3
   K=[3*x[1]<=1,3*x[2]<=1,3*(h+x[0])<=1]
   K.extend(3*(y[k]-x[k])>=-1 for k in range(3))
   K.extend(3*(w[k]-u[k])>=-1 for k in range(3))
   K.extend(3*x[k]>=3*t-2 for k in range(3))
   K.extend(3*u[k]>=3*t-2 for k in range(3))
   center.append(z3.And(K))
   # axis cuts on triangular cap and T minus S(T)
   if i==0:
    g.add(z3.Or(z3.And(x[1]<x[2],Q[2]<=x[2]-t,u[2]<=x[2]),z3.And(3*x[1]>=1,z3.Implies(3*h>1,3*x[1]>1),Q[2]-x[2]>=0)))
   if i==1:
    z=Q[0]-x[1]
    g.add(z3.Or(z<=0,z3.And(z>=t,z>=-A[2],z>=z3.If(3*h<=1,h,Z(F(1,3))))))
   if i==2:
    z=Q[1]-P[0]
    g.add(z3.Or(z>=0,z<=-z3.If(3*h<=1,h,Z(F(1,3)))))
   # sharper comparison using sign of the linear polynomial
   for w0,a0,a1 in ((Q[2]-x[1], 2*x[1]+x[2]-1, x[2]-x[1]),(Q[1]-x[2], x[2]-x[1],1-x[1]-2*x[2])):
    s0=a0+Z(p)*a1;s1=a0+Z(q)*a1
    g.add(z3.Or(s0>=0,s1>=0,w0<0),z3.Or(s0<=0,s1<=0,w0>0))
  g.add(z3.Or(3*h<=1,*center))
  g.add(z3.Or(z3.And(E1[0]>=0,E1[1]<=0),z3.And(E1[0]<=0,E1[1]>=0)))
  if self.U[0]==self.U[1]:
   g.add(z3.Or([s*(x-y)>=t for x,y in zip(X,Y) for s in (1,-1)]))
  if extra:
   rat(sub(X,Y),sub(U,V))
   rat(C,W)
 def signs(self,t):
  x,(i,h,k)=t
  p=self.forms3(x)
  return tuple(self.atom(v,(j==i)^k)for j,v in enumerate(p))
 def implications(self,id,L):
  r=set()
  for a in L:
    if a==1:continue
    if a==-1:
      self.s.add_clause([-id]);return set()
    self.s.add_clause([-id,2*a]);r.add(abs(a))
  return r
 def orbit_id(self,x):return self.variable('B',x)
 def litP(self,t):
  x,(i,h,k)=t
  z=self.forms3(x)
  return tuple(self.signs(t))+(self.atom(sub(z[0],scale(self.h,H*3)),(i==0)^k),)
 def litB(self,t):
  x,(i,h,k)=t
  z=self.forms3(x)
  A=scale(sub(self.N,self.t),H*3)
  return self.signs(t)+tuple(self.atom(sub(A,v),not ((j==i)^k))for j,v in enumerate(z))
 def binfo(self,t):
  v=self.orbit_id(t)
  if v not in self.BD:
    a=self.litB(t)+self.litB(orient(t,0,1))
    self.BD[v]=(v,self.implications(v,a),a)
  return self.BD[v]
 def label(self,t):
  if t not in self.Y:
    v=self.variable('P',t)
    L=self.litP(t)
    A=self.implications(v,L)
    b=self.orbit_id(t);self.s.add_clause([-v,-b])
    for k in (3,4):
      z=self.direct(t,k)
      w,K,J=self.binfo(z)
      self.s.add_clause([-v,w])
      A.update(K)
      L+=J
    self.Y[t]=v,A,L
  return self.Y[t]
 def group(self,t):
  b=self.orbit_id(t)
  if b in self.OB:return self.OB[b]
  use=set()
  Y=[]
  def put(y):
    v,A,L=self.label(y)
    use.update(A)
    if -1 not in L:Y.append(y)
    return v
  def nonoverlap(B):
    for i,j in combinations(B,2):self.s.add_clause([-i,-j])
  for h in (0,1):
    x=orient(t,0,h)
    S=self.signs(x)
    use.update(abs(s)for s in S if abs(s)>1)
    W=[put(orient(x,j,0))for j in range(3)]
    if -1 not in S:self.s.add_clause([-2*s for s in S if s!=1]+[b]+W)
    nonoverlap(W)
  k,K,J=self.binfo(t);use.update(K)
  for j in range(3):
    x=orient(t,j,0)
    W=[put(self.back(x,j)) for j in range(3,7)]
    self.s.add_clause([-b]+W)
    nonoverlap(W)
  self.OB[b]=(use,Y)
  self.points.append(t)
  return use,Y
 def search(self,start,depth,cap):
  use=set();Q=set(start);seen=set()
  for i in range(depth):
   R=set()
   for t in Q:
    b=self.orbit_id(t)
    if b in seen:continue
    seen.add(b)
    A,Y=self.group(t);use.update(A)
    for y in Y:
     if not all(self.value(a) for a in self.Y[y][2]):continue
     R.update(self.direct(y,k)for k in (0,3,4))
    if len(seen)>cap:break
   B=self.sat(use)
   if B is not None:return B
   if len(seen)>cap or not R:break
   Q=R
  return None
 def solve(self,L):
  for n in range(L):
   u=perf_counter()
   r=self.g.check()
   self.stats['z3']+=perf_counter()-u
   if r==z3.unsat:return 'done',n,self.stats
   assert r==z3.sat
   self.model()
   for k in range(5):
    start=[(a,(0,0,1))]
    if k>0:start.extend([(a,(0,1,1)),(empty,(0,0,1))])
    if k>2:start.extend([(empty,(0,0,0)),(a,(0,1,0))])
    B=self.search(start,(3,3,5,7,12)[k],(400,400,1000,2000,4000)[k])
    if B is not None:break
   self.stats[k]+=1
   if n%10==0:print(n,k,self.current,len(B)if B else None,len(self.OB),len(self.Y),round(self.stats['z3'],2),round(perf_counter()-u,3),flush=True)
   if B is None:return 'open',n,self.stats,self.current
   if not B:return 'done',n+1,self.stats
   self.g.add(z3.Or([self.ls(-a)for a in B]))
  return 'limit',n+1,self.stats,self.current
