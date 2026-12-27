from fractions import Fraction as Q
from itertools import product
from collections import Counter
def graphs(d,m):
 A={Q(m-b*d,a-b) for a,b in product(range(m+1),repeat=2) if a!=b}
 def canon(x):
  n=len(x)
  y=tuple((j,i) for i,j in x[::-1])
  return min(z[k:]+z[:k] for z in [x,y] for k in range(n))
 for a in sorted(A):
  if not 0<a<=Q(d,2):continue
  D=[(x,y)for x,y in product(range(m+1),repeat=2)if a*x+(d-a)*y==m]
  seen=set()
  for V in product(D,repeat=d):
   if sum(x for x,y in V)!=m:continue
   # l_i+r_i=x_i, l_{i+1}+r_{i-1}=y_i
   # r_{i+1}=r_{i-1}+x_{i+1}-y_i
   for r0 in range(V[0][0]+1):
    R=[0]*d;R[0]=r0
    for i in range(d-1):
     j=2*(i+1)%d
     R[j]=R[j-2]+V[j][0]-V[j-1][1]
    if not all(0<=R[i]<=V[i][0] for i in range(d)):continue
    L=[V[i][0]-R[i] for i in range(d)]
    if not all(R[i-1]+L[(i+1)%d]==V[i][1] for i in range(d)):continue
    x=canon(tuple(zip(L,R)))
    if x in seen:continue
    seen.add(x)
    M=[x[i][0]+x[i-1][1] for i in range(d)] # spoke i
    yield a,x,M
if __name__=='__main__':
 G=list(graphs(5,16));print(len(G));print(Counter(a for a,x,m in G));
 for j,(a,x,m) in enumerate(G):print(j,a,x,m)
