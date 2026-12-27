from geom import *
def coeff(p):
 t=(p-1)/(p*p-p+1)
 return t,p*t,(p+1)*t,1-(2*p-1)*t,1+(2-p)*t
def line(p):
 t,a,u,v,w=coeff(p)
 return [1-(p-1)*t,a,-t]
def delim(a,b):
 T0,A0,P0,Q1,R0=coeff(a);T1,A1,P1,Q0,R1=coeff(b)
 return (T0,T1),(A0,A1),(P0,P1),(Q0,Q1),(min(R0,R1),F(1155,1000))
def Z(x):
 if type(x)==int:return z3.IntVal(x)
 return z3.Q(x.numerator,x.denominator)
class Hull(Tilt):
 def slice(self,p,q,extra=2):
  g=self.g
  (t0,t1),(a0,a1),(r0,r1),(s0,s1),(l0,l1)=delim(p,q)
  N,A,X,U,Y,V=self.z
  g.add(-A[2]>=Z(t0),-A[2]<=Z(t1),A[1]>=Z(a0),A[1]<=Z(a1))
  g.add(A[1]>=-Z(p)*A[2],A[1]<=-Z(q)*A[2])
  for t in [p,(p+q)/2,q]:
   wt=line(t)
   g.add(sum(v*Z(w) for v,w in zip(A,wt))<=1)
  g.add(sum((Z(a)+Z(b))*z for a,b,z in zip(line(p),line(q),A))>=1+sum(Z(a*b) for a,b in zip(line(p),line(q))))
  h=z3.Real('h')
  g.add(h>=-X[0],h>=-Y[0],h*8<5)
  def link(x,u,H):
   g.add(-u[0]>=x[1]*Z(s0)+x[2]*Z(l0),-u[0]<=x[1]*Z(s1)+x[2]*Z(l1))
   g.add(u[1]>=-x[1]*Z(r1)+x[2]*Z(s0),u[1]<=-x[1]*Z(r0)+x[2]*Z(s1))
   g.add(u[2]>=x[1]*Z(l0)+x[2]*Z(r0),u[2]<=x[1]*Z(l1)+x[2]*Z(r1))
   if extra:
    for i,(lo,hi),(lo2,hi2) in [(0,(-s1,-s0),(-l1,-l0)),(1,(-r1,-r0),(s0,s1)),(2,(l0,l1),(r0,r1))]:
     a=A[(i+1)%3]-A[i];b=A[(i+2)%3]-A[i]
     g.add(u[i]<=x[1]*Z(lo)+x[2]*Z(lo2)+H*(a-Z(lo)+b-Z(lo2)))
     g.add(u[i]>=x[1]*Z(hi)+x[2]*Z(hi2)+H*(a-Z(hi)+b-Z(hi2)))
     g.add(u[i]<=x[1]*Z(lo)+x[2]*Z(hi2)+H*(a-Z(lo)))
     g.add(u[i]>=x[1]*Z(hi)+x[2]*Z(lo2)+H*(a-Z(hi)))
     g.add(u[i]<=x[1]*Z(hi)+x[2]*Z(lo2)+H*(b-Z(lo2)))
     g.add(u[i]>=x[1]*Z(lo)+x[2]*Z(hi2)+H*(b-Z(hi2)))
  for x,u in ((X,U),(Y,V)):link(x,u,Z(F(5,8)))
  C=[z3.Real('c'+str(i)) for i in range(3)]
  F0=[z3.Real('f'+str(i)) for i in range(3)]
  B=[F0[i]-A[i] for i in range(3)]
  link(C,B,1)
  g.add(28*(C[0]-h)>1)
  if extra<2:return
  m=(h,0,0);M=(1,z3.Real('M1'),z3.Real('M2'))
  n=(z3.Real('n0'),z3.Real('n1'),A[2]);N=(A[0],z3.Real('N1'),z3.Real('N2'))
  for i in range(3):
   if i:g.add(M[i]<=1-h,M[i]*14>1)
   g.add(n[i]<=N[i],28*(F0[i]-n[i])>1,28*(N[i]-F0[i])>1)
   g.add(28*(C[i]-m[i])>1,28*(M[i]-C[i])>1)
   g.add(n[i]+U[i]>=0,n[i]+V[i]>=0)
  g.add(n[0]>=A[2]+Z(l0)*h,n[1]>=A[2]+Z(r0)*h)
  g.add(N[1]<=A[0]-Z(s0)*h,N[2]<=A[0]-Z(l0)*h)
  g.add(N[1]>=A[1]+Z(s0)*M[2]-Z(r1)*(1-h-M[2]))
  g.add(N[2]>=A[2]+Z(l0)*M[1], N[2]>=A[2]+Z(r0)*M[2])
  g.add(n[0]<=A[0]-Z(l0)*M[2],n[0]<=A[0]-Z(s0)*M[1])
  g.add(n[1]<=A[1]-Z(r0)*M[1]+Z(s1)*(1-h-M[1]))
  lo,hi=z3.Reals('lo hi')
  g.add(lo>=0,hi<1)
  for i in range(3):
   j,k=self.U
   L=[];R=[]
   for shift,mn,mx,t in ((X,m,M,i-j),(Y,m,M,i-k),(U,n,N,i+j),(V,n,N,i+k)):
    a=mn[t%3]+shift[t%3];b=mx[t%3]+shift[t%3]
    L.append(a);R.append(b)
    g.add(a>=lo,b<=hi)
   g.add(z3.Or([x==lo for x in L]),z3.Or([x==hi for x in R]))
  g.add(z3.Implies(lo>0,M[1]+M[2]>=1))
  if extra==2:return
  b=z3.Real('trace')
  W=[z3.Real('W%d'%i)for i in range(3)]
  Q=[z3.Real('Q%d'%i)for i in range(2)]+[0]
  g.add(W[1]>0,W[2]>0,b==1-W[1]-W[2], b>=0)
  for i in range(3):
   g.add(W[i]>=0,W[i]<=1-h,Q[i]>=0,Q[i]<=1-sum(n))
   if i==1:g.add(W[i]<=M[2])
   if i==2:g.add(W[i]<=M[1])
  for i in range(3):
   j,k=self.U
   L=[]
   for shift,mn,lens,t in ((X,m,W,i-j),(Y,m,W,i-k),(U,n,Q,i+j),(V,n,Q,i+k)):
    a=mn[t%3]+shift[t%3];b0=lens[t%3]
    L.append(z3.If(a==0,b0,0))
   g.add(sum(L)==b)
