from lean import *
def ext(x,y,a,b):return a*x+b*y
class Tops(Lean):
 def link(self,p,q,x,u,M):
  N,A,_,_,_,_=self.z;g=self.g
  (t0,t1),(a0,a1),(r0,r1),(s0,s1),(l0,l1)=delim(p,q)
  s=A[0]-A[1];l=A[0]-A[2];r=A[1]-A[2]
  # constraints u= Sx
  B=[(-u[0],s,l,s0,s1,l0,l1),(u[1],-r,s,-r1,-r0,s0,s1),(u[2],l,r,l0,l1,r0,r1)]
  for z,a,b,c,d,f,k in B:
   g.add(z>=Z(c)*x[1]+Z(f)*x[2],z<=Z(d)*x[1]+Z(k)*x[2])
   g.add(z>=Z(d)*x[1]+Z(k)*x[2]+M*(a-Z(d)+b-Z(k)),z<=Z(c)*x[1]+Z(f)*x[2]+M*(a-Z(c)+b-Z(f)))
  # added upper bound from u2-x1 and x2-u1
  g.add(u[2]-x[1]<=M*r,x[2]-u[1]<=M*r)
  g.add(u[2]-x[1]>=M*(l-1)-(M-x[1]-x[2])*(Z(l1)-1))
 def range(self,p,q,z,w,extra=0):
  g=self.g;N,A,X,U,Y,V=self.z;h,t=self.A[-2:]
  H=1-t;m=z3.Real('floor');g.add(m>=0)
  D=self.K
  kappa0,kappa1=Z(kappa(q)),Z(kappa(p))
  C0,C1=Z(F(1,3)),Z(F(5,8))
  t0,t1=Z(coeff(p)[0]),Z(coeff(q)[0]);r0,r1=Z(coeff(p)[2]),Z(coeff(q)[2])
  l0,l1=Z(min(coeff(p)[4],coeff(q)[4])),Z(F(1155,1000))
  s0,s1=Z(coeff(q)[3]),Z(coeff(p)[3])
  s=A[0]-A[1];l=A[0]-A[2];r=A[1]-A[2]
  g.add(t<=C0)
  L,RG=z3.Reals('LP RP')
  for x,y,lo,hi in [(L,l,l0,l1),(RG,r,r0,r1),(L-RG,s,s0,s1)]:
   g.add(x>=lo*t,x<=hi*t,x>=hi*t+C0*(y-hi),x<=lo*t+C0*(y-lo))
  g.add(L>=-A[2],L>t,t>RG,RG>0,L>RG)
  g.add(z[0]==H,z3.Sum(z)==1,z3.Sum(w)==1,w[1]>=z[2],w[2]<=z[1],w[2]<t)
  self.link(p,q,z,sub(w,A),C0)
  for g0 in z+w:g.add(g0>=m,g0<=H)
  for i,x,u in D:
   self.link(p,q,x,u,C1)
   P=add(N,x);Q=add(A,u)
   c=z3.If(3*h>1,C0,h)
   g.add(x[1]>=m,x[2]>=m,h+x[0]>=m)
   g.add(Q[0]>=L+m,Q[1]>=RG+m,Q[2]>=m)
   g.add(Q[2]+L<=H,Q[1]+L-RG<=H)
   g.add(x[1]+t<=H,x[2]+t<=H)
   if i==0:
    lower=z3.And(x[1]<x[2],x[2]>=L,Q[2]+L<=x[2],x[1]-kappa1*x[2]<=C0*(1-kappa0)-t)
    upper=z3.And(x[1]>=C0+kappa0*x[2],z3.Implies(3*h>1,x[1]>C0),Q[2]-x[2]>=t-RG)
    if self.U==(0,1):g.add(upper)
    else:g.add(z3.Or(lower,upper))
   if i==1:
    g.add(z3.Or(Q[0]<=x[1],Q[0]-x[1]>=t+L-RG))
   if i==2:
    g.add(z3.Or(Q[1]>=P[0],P[0]-Q[1]>=t+L-RG))
  # upper support witness
  def cover(z,w,k,top=None):
   use=[]
   for b,(i,x,u)in enumerate(D):
    for s0 in (0,1):
     t0=((-k if s0 else k)-i)%3
     x1,w1=(w,z) if s0 else(z,w)
     y=sub(shift(x1,t0),x);v=sub(shift(w1,-t0),u)
     R=[y[0]>=h,y[1]>=0,y[2]>=0]
     _,xx,uu=D[1-b]
     B=add(y,xx)+add(v,uu)
     R.extend(a>=m for a in B)
     R.extend(a<=H for a in B)
     if top==1 and t0==0:R.append(y[0]==1)
     if top==0:
      if not s0:R.append(y[-t0%3]==(h if t0==0 else 0))
      if s0 and t0==2:R.append(y[0]==1)
     use.append(z3.And(R))
   g.add(z3.Or(use))
   return use
  self.profile=[]
  for k in range(3):self.profile.append(cover(z,w,k,1))
  if extra:
   z0=z3.Reals('l0 l1 l2');w0=z3.Reals('m0 m1 m2')
   g.add(z0[0]==m,z3.Sum(z0)==1,z3.Sum(w0)==1)
   for v0 in z0+w0:g.add(v0>=m,v0<=H)
   self.link(p,q,z0,sub(w0,A),1)
   for k in range(3):self.profile.append(cover(z0,w0,k,0))
  if extra>=2:
   for i,x,u in D:
    for k in range(3):
     if k!=i:cover(add(N,x),add(A,u),k,None)
 def scope(self,p,q,extra=0):
  super().scope(p,q,0)
  N,A,X,U,Y,V=self.z
  self.K=[(self.U[0],X,U),(self.U[1],Y,V)]
  if self.U==(0,1):
   self.g.add(X[1]>Y[1],U[1]<V[1],U[2]>V[2],X[0]<Y[0])
  else:
   self.g.add(z3.Or(X[1]!=Y[1],X[2]!=Y[2]))
  self.zp=z3.Reals('w0 w1 w2');self.wp=z3.Reals('w3 w4 w5')
  self.range(p,q,tuple(self.zp),tuple(self.wp),extra)
 def show(self):
  m=self.g.model()
  def val(x):
   y=m.eval(x,model_completion=True)
   return round(y.numerator_as_long()/y.denominator_as_long(),4)
  print(' '.join(''.join('DdEe'[q] for q,x in enumerate(z)if bool(m.eval(x)))for z in self.profile),tuple(map(val,self.A[1:]+self.zp+self.wp)),flush=True)
