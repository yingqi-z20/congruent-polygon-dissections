from tops import *
class Sharp(Tops):
 def scope(self,p,q,E=0):
  Lean.scope(self,p,q)
  g=self.g;N,A,X,U,Y,V=self.z;h,t=self.A[-2:]
  C=Z(F(1,3));half=Z(F(1,2))
  self.K=K=[(self.U[0],X,U),(self.U[1],Y,V)]
  m=z3.Real('floor')
  M1,M2,n0,n1,N1,N2=z3.Reals('M1 M2 n0 n1 N1 N2')
  M=(1,M1,M2);mP=(h,0,0);NS=(A[0],N1,N2);nS=(n0,n1,A[2])
  g.add(t<=C,m>=0,M1>=t,M2>=t,M1<=1-h,M2<=1-h)
  (t0,t1),(a0,a1),(r0,r1),(s0,s1),(l0,l1)=delim(p,q)
  k0,k1=kappa(q),kappa(p)
  b0,b1=1/(q+1),1/(p+1)
  c0,c1=(1+k0+k0*k0)/(3*(1+k0)),(1+k1+k1*k1)/(3*(1+k1))
  l=A[0]-A[2];r=A[1]-A[2];s=A[0]-A[1]
  g.add(h<=1-Z(b0))
  g.add(n0>=A[2]+Z(l0)*h,n1>=A[2]+Z(r0)*h)
  g.add(N1<=A[0]-Z(s0)*h,N2<=A[0]-Z(l0)*h)
  g.add(N1>=A[1]+Z(s0)*M2-Z(r1)*(1-h-M2))
  g.add(N2>=A[2]+Z(l0)*M1,N2>=A[2]+Z(r0)*M2)
  g.add(n0<=A[0]-Z(l0)*M2,n0<=A[0]-Z(s0)*M1)
  g.add(n1<=A[1]-Z(r0)*M1+Z(s1)*(1-h-M1))
  for i,x,u in K:
   self.link(p,q,x,u,Z(F(5,8)))
   for a,b,v in [(mP,M,x),(nS,NS,u)]:
    for j in range(3):
     g.add(m<=a[j]+v[j],1-t>=b[j]+v[j])
   if i==1:
    g.add(-x[0]+Z(k0)*x[1]+(1+Z(k0))*t<=1-Z((1-k1)/3))
   if i==2 and E%2:
    g.add(3*x[2]>1,-x[0]>=Z(b0),x[2]>=Z(c0))
   if i==2 and not E%2:
    w=x[2]+Z(k0/(1+k0))*x[1]
    g.add(h<Z(b1),-3*x[0]<=1,x[2]<=Z(b1/2),s>r)
    g.add(h<=Z(b1)*(1-w/Z(c1)),M1>=1-Z(b1)+w)
    g.add(n1<=-Z(r0)*w,n1<0)
    for j,y,v in K:
      g.add(v[1]>=m+Z(r0)*w, v[1]>0, m<y[1],m<y[2],A[2]+v[2]<y[1])
  for j in range(3):
   lo=[];hi=[]
   for i,x,u in K:
    for k,y,a,b in [(j-i,x,mP,M),(j+i,u,nS,NS)]:
     l=k%3;lo.append(m==a[l]+y[l]);hi.append(1-t==b[l]+y[l])
   g.add(z3.Or(lo),z3.Or(hi))
  g.add(z3.Implies(m>0,M1+M2>=1))
  if self.U==(2,2):
   assert not E%2
  if self.U==(1,2):
   g.add(z3.Or(X[1]!=Y[1],X[2]!=Y[2]))
  # centroid
  if E>=2:
   cs=z3.Reals('c0 c1 c2');ws=z3.Reals('f0 f1 f2')
   g.add(sum(cs)==1,sum(ws)==1)
   self.link(p,q,cs,sub(ws,A),1)
   for v,v0,v1 in [(cs,mP,M),(ws,nS,NS)]:
    for k in range(3):
     for d in (v[k]-v0[k],v1[k]-v[k]):
      g.add(28*d>1)
   for k in range(3):g.add(3*sum(cs[(k-i)%3]+x[(k-i)%3]+ws[(k+i)%3]+u[(k+i)%3] for i,x,u in K)==4)
  if E>=4:
   z=z3.Reals('w0 w1 w2');w=z3.Reals('w3 w4 w5')
   self.range(p,q,tuple(z),tuple(w),2)
