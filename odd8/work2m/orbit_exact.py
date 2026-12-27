"""Verify the unit-radius Hall obstruction in the two sample 22-gons.
All bounds are rational. The printed lists include only strict comparisons.
"""
from fractions import Fraction as F

m=11
def poly(u):return u**5-u**4-4*u**3+3*u**2+3*u-1
lo,hi=F(19,10),F(2)
for _ in range(96):
 mid=(lo+hi)/2
 if poly(mid)>0:hi=mid
 else:lo=mid
assert poly(lo)<0<poly(hi)
def neg(t):return -t[1],-t[0]
def add(s,t):return s[0]+t[0],s[1]+t[1]
def mul(s,t):
 v=[x*y for x in s for y in t]
 return min(v),max(v)
def amp(t):
 if t[0]>=0:return t
 if t[1]<=0:return neg(t)
 return F(0),max(t[1],-t[0])
def N(indices):
 h=[amp(sumcoord(indices,i)) for i in range(m)]
 return tuple(max(y)for y in zip(*h))
def sumcoord(indices,i):
 z=(F(0),F(0))
 for j in indices:z=add(z,delta[(j+i)%(2*m)])
 return z
delta=[(F(1),F(1))]*2
for j in range(2,2*m):delta.append(add(mul((lo,hi),delta[-1]),neg(delta[-2])))
def evaluate(h,sizes):
 walls=[mul((k,k),h)for k in sizes]
 def loc(indices):
  left,right=N(indices)
  for i,(a,b)in enumerate(walls):
   if right<a:return i%2
   if left<=b:return -1
  return 2
 assert loc(())==0 and loc((0,))==1
 flags=[]
 for r in range(m):
  if loc((0,r))!=0:continue
  if all(loc((0,r,j+m))in (0,2)for j in range(2*m)if j not in (0,r)):flags.append(r)
 return flags
def check(flags,k,T,claimed):
 e=sum(all((ell+t*r)%m in T for t in (-1,1))for ell in(0,k)for r in flags)
 b=int(0 in T)+int(k in T)
 assert (e,b)==claimed and 2*m*e+b>2*m*len(T)
 print('k=%d'%k,sorted(T),2*m*e+b,'>',2*m*len(T))
if __name__=='__main__':
 tau=delta[5]
 flags=evaluate(tau,(3,4,9,10,13))
 print('double',flags)
 assert flags==[5,6,8,9]
 check(flags,3,{0,6,5,1},(4,1))
 check(flags,4,{2,9,6,10,5},(6,0))
 check(flags,5,{0,10},(2,1))
 eta=(2-hi,2-lo)
 flags=evaluate(eta,(11,15,26))
 print('single',flags)
 assert flags==[3,4,5,6,8]
 check(flags,3,{0,6,5},(4,1))
 check(flags,4,{0,8,3},(3,1))
 check(flags,5,{0,10},(2,1))
