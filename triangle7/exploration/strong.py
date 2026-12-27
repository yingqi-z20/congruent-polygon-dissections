from axis import *
def kappa(p):return (2-p)/(2*p-1)
class BetterOrbit(Orbit):
 def improve(self,p,q):
  self.tighten()
  g=self.g
  N,A,X,U,Y,V=self.z
  h=z3.Real('h')
  cl=Z(F(1,3))
  K=[Z(kappa(q)),Z(kappa(p))]
  # fixed axis if u=0
  if self.U==(0,0):
   g.add(h>cl)
  M=[(self.U[0],X,U),(self.U[1],Y,V)]
  centered=[]
  for j,(i,x,u)in enumerate(M):
   _,y,v=M[1-j]
   a,b=add(N,x),add(A,u)
   sx,sy=x[1],x[2]
   if i==0:
    g.add(z3.Or(z3.And(u[2]<=sy,sx<sy,sx<=K[1]*sy),z3.And(sx>sy,sx>=cl+K[0]*sy,z3.Implies(h>cl,sx>cl))))
   # b2-x1=t[(2-p)x1+(p+1)x2-1]
   # b1-x2=t[p-(p+1)x1-(2p-1)x2]
   for left,m,n in [(b[2]-sx,(2-Z(p))*sx+(Z(p)+1)*sy-1,(2-Z(q))*sx+(Z(q)+1)*sy-1),(b[1]-sy,Z(p)-(Z(p)+1)*sx-(2*Z(p)-1)*sy,Z(q)-(Z(q)+1)*sx-(2*Z(q)-1)*sy)]:
     g.add(z3.Implies(z3.And(m<0,n<0),left<0))
     g.add(z3.Implies(z3.And(m>0,n>0),left>0))
     g.add(z3.Implies(z3.And(m<=0,n<=0),left<=0))
     g.add(z3.Implies(z3.And(m>=0,n>=0),left>=0))
   # center assignment
   c=[h<=cl-x[0],sx<=cl,sy<=cl]
   c.extend([cl+v[k]-u[k]>=0 for k in range(3)])
   c.extend([cl+y[k]-x[k]>=0 for k in range(3)])
   # if S(-x) outside T then P fills near -x and a central mirror overlap ensues
   c.extend([cl-u[k]>=0 for k in range(3)])
   centered.append(z3.And(c))
  g.add(z3.Or(h<=cl,*centered))
 def lit(self,t,inverse=False):
  if inverse and self.U==(0,0):
   x,(i,h,k)=t
   v=sub(self.forms3(x)[0],scale(self.N,H))
   return super().lit(t,True)+(self.atom(v,False),)
  return super().lit(t,inverse)
