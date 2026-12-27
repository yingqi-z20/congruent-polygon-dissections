from sharp import *
def fix(A,p,E):
 A.scope(p,p,E)
 g=A.g;N,A0,X,U,Y,V=A.z;h,t=A.A[-2:];m=z3.Real('floor')
 tau,a,r,s,l=coeff(p);k=kappa(p);b=1/(p+1);c=1-b-tau/l
 for i,x,u in A.K:
  g.add(u[1]==Z(s)*x[2]-Z(r)*x[1],u[2]==Z(l)*x[1]+Z(r)*x[2])
  if i==2 and not E%2:
   w=x[2]+Z(k/(1+k))*x[1]
   g.add(h<=Z(b)*(1-w/Z(c)),x[1]>=Z(tau/(2*l)))
  if i==1:
   g.add(-x[0]+Z(k)*x[1]+(1+Z(k))*t<=Z(1-tau/l))
 for a,b in zip(A0,line(p)):g.add(a==Z(b))
