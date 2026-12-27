from pair import *
class Lean(Engine):
 def base(self):
  self.z=[tuple(map(self.form,z)) for z in self.V]
 def scope(self,p,q,extra=0):
  g=self.g;h,t=self.A[-2:]
  N,A,X,U,Y,V=self.z
  g.add(self.A[0]==1,A[0]<1,3*A[0]>2,3*A[2]>-1,A[2]<0)
  g.add(A[1]<-2*A[2],A[1]>-A[2],A[1]>=-Z(p)*A[2],A[1]<=-Z(q)*A[2])
  g.add(8*h<5,t>0,t<=h,50*t<19,231*t>=-200*A[2])
  for r in [p,(p+q)/2,q]:
   g.add(sum(v*Z(w)for v,w in zip(A,line(r)))<=1)
  g.add(sum((Z(a)+Z(b))*z for a,b,z in zip(line(p),line(q),A))>=1+sum(Z(a*b)for a,b in zip(line(p),line(q))))
  (t0,t1),(a0,a1),(r0,r1),(s0,s1),(l0,l1)=delim(p,q)
  K=[(self.U[0],X,U),(self.U[1],Y,V)]
  E1=[];center=[]
  for j,(i,x,u)in enumerate(K):
   _,y,w=K[1-j]
   g.add(x[0]<0,x[1]>=0,x[2]>=0,-x[0]<=h,-x[0]>=t,x[1]+2*t<=1,x[2]+2*t<=1)
   b=add(A,u)
   g.add(b[0]>t,b[1]>=t*Z(r0),b[2]>=0,b[2]+2*t<1,b[1]+(1+Z(s0))*t<=1,b[0]+t<=1)
   g.add(-u[0]>x[2],-u[0]<x[1]+6*x[2]/5)
   g.add(-x[1]<u[1],u[1]<x[2])
   g.add(u[2]>x[1],u[2]<6*x[1]/5+x[2])
   g.add(-u[0]>=x[1]*Z(s0)+x[2]*Z(l0),-u[0]<=x[1]*Z(s1)+x[2]*Z(l1))
   g.add(u[1]>=-x[1]*Z(r1)+x[2]*Z(s0),u[1]<=-x[1]*Z(r0)+x[2]*Z(s1))
   g.add(u[2]>=x[1]*Z(l0)+x[2]*Z(r0),u[2]<=x[1]*Z(l1)+x[2]*Z(r1))
   g.add(8*u[2]<5*(A[0]-A[2]),-8*u[0]<5*(A[0]-A[2]))
   for k in (1,2):
    a=x[(1-k)%3]-u[(1+k)%3]
    b0=u[(2+k)%3]-x[(2-k)%3]
    if k==1:a,b0=-a,-b0
    g.add(a>=Z(p)*b0,a<=Z(q)*b0)
   g.add(x[1]+u[1]>=Z(kappa(q))*(x[2]+u[2]),x[1]+u[1]<=Z(kappa(p))*(x[2]+u[2]))
   E1.append(x[-i%3]+u[i]-y[-i%3]-w[i])
   if i==0:
    g.add(z3.Or(z3.And(x[1]<x[2],b[2]<=x[2]-t,u[2]<=x[2]),z3.And(3*x[1]>=1,b[2]-x[2]>=0)))
   if i==1:
    a=b[0]-x[1]
    g.add(z3.Or(a<=0,a>=t))
   if i==2:
    a=b[1]-1-x[0]
    g.add(z3.Or(a>=0,a<=-t))
   M=[3*x[1]<=1,3*x[2]<=1,3*(h+x[0])<=1]
   M.extend(3*(y[k]-x[k])>=-1 for k in range(3))
   M.extend(3*(w[k]-u[k])>=-1 for k in range(3))
   M.extend(3*x[k]>=3*t-2 for k in range(3))
   M.extend(3*u[k]>=3*t-2 for k in range(3))
   center.append(z3.And(M))
  g.add(z3.Or(3*h<=1,*center))
  if self.U[0]==self.U[1]:
   g.add(z3.Or(X[0]<Y[0],z3.And(X[0]==Y[0],X[1]<Y[1])))
   g.add(z3.Or([k*(x-y)>=t for x,y in zip(X,Y) for k in (-1,1)]))
  else:
   g.add(z3.Or(z3.And(E1[0]>=0,E1[1]<=0),z3.And(E1[0]<=0,E1[1]>=0)))
  self.favored=Counter()
 def sat(self,use):
  values=[a if self.value(a) else -a for a in use]
  values.sort(key=lambda x:(-self.favored[x],abs(x)))
  A=[2*a for a in values]
  s=self.s
  if s.solve(assumptions=A):return None
  B=s.get_core() or []
  if len(B)>8:
    for i in list(B):
     if i in B and not s.solve(assumptions=[a for a in B if a!=i]):B=s.get_core() or []
  B=tuple(a//2 for a in B)
  self.cut.append(B);self.favored.update(B)
  return B
