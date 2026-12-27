import cmath,sys,math
from collections import defaultdict
from math import pi
V=cmath.exp(1j*pi/12)
class Grid:
 def __init__(self,sr=1,z=4+3j,ABC=(11,7,4),q=3,p=8,n=24,tr=0,ph=0):
  self.p=p;self.q=q;self.z=z;self.A=ABC[1];self.D=ABC[0]
  v=cmath.exp(2j*pi/n);self.V=v
  self.N=v**(.5+ph)
  self.r=[u*math.cos(pi/n)for u in ABC]
  self.h=defaultdict(dict)
  self.initial=[]
  for g in range(p+q):
   for j,u in enumerate(self.r):
    if j or g>=p:
     for k in [1,-1]:
      self.h[g][round(u*k,9)]=u*k;self.initial.append((g,round(u*k,9),'+-'[k==-1]+'DAB'[j]))
  self.shifts=[(i%p,p+i%q,z*v**i)for i in range(n)]+[((i-sr)%p,p+(i-tr)%q,z.conjugate()*v**i)for i in range(n)]
  self.edges=[(g,h,(u/self.N).real)for g,h,u in self.shifts]
 def grow(self):
  w={g:u.copy()for g,u in self.h.items()}
  for g,h,t in self.edges:
   for x in w[g].values():
    if abs(x+t)<self.D+1e-8:self.h[h][round(x+t,9)]=x+t
   for x in w[h].values():
    if abs(x-t)<self.A+1e-8:self.h[g][round(x-t,9)]=x-t
 def groups(self):
  p={}
  def find(x):
   if x not in p:p[x]=x
   if p[x]!=x:p[x]=find(p[x])
   return p[x]
  for g,h,t in self.edges:
   for m,x in self.h[g].items():
    p[find((g,m))]=find((h,round(x+t,9)))
  G=defaultdict(list)
  for g,m,r in self.initial:G[find((g,m))].append((g,r))
  return list(G.values())
 def report(self):
  for j in range(4):
   self.grow()
   if j<3:
    g=self.groups()
    print(j+1,[len(u)for u in self.h.values()],len(g),[len(x)for x in g])
    if j==1:print(g)
   else:print(4,[len(u)for u in self.h.values()])
if __name__=='__main__':
 for sr in range(3):
  print(sr);Grid(sr).report()
