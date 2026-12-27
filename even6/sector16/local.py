from corners import *
from itertools import combinations
def local(V,N=1,cert=False):
 def label(j,e,k,sigma,x,y,tau,side):
  direct=e==tau
  j=(j+5*sigma-int(not direct))%10
  if not direct:x,y,side=y,x,side^1
  return 1<<(20*((x+y)*(x+y+1)//2+x)+j*2+side)
 M=10*(N+1)*(N+2)
 cells=[[] for _ in range(M)]
 for g in range(N+1):
  for x in range(g+1):
   y=g-x
   for sigma,tau,side in product(range(2),repeat=3):
    mask=0;count=0
    for j,e,k in V:
     assert k in (0,2)
     h=(k//2)^sigma
     if g+h>N:continue
     mask|=label(j,e,k,sigma,x+h,y,tau,side);count+=1
    if mask.bit_count()!=count:continue
    m=mask
    while m:
     f=m&-m;cells[f.bit_length()-1].append((mask,(x,y,sigma,tau,side)));m^=f
 def solve(m):
  if m==0:return ['OK']
  i=(m&-m).bit_length()-1
  for a,p in cells[i]:
   if a&m==a:
    s=solve(m^a)
    if s:return [p]+s
  return None
 return solve((1<<M)-1)
if __name__=='__main__':
 for j,G in enumerate(graphs(5,16)):
  V=list(each(G,0));print('start',j,len(V))
  for k in range(5):
   V=[v for v in V if local(v,k)]
   print(k,len(V),V[:1])
   if not V:break
