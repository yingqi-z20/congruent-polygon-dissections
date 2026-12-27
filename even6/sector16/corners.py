from graphs import *
def polar(X,i):
 return (X[1],X[0])if i else X
def corners_one(L,R,c):
 shifts=[0,1,2] # 0,V,W
 def check(v,j):
  n0,n1,n2=[sum(k==s and (e in [0,1]) and j0==j for j0,e,k in v)for s in shifts]
  return n0,n1,n2
 for l in combinations(range(6),L):
  for r in combinations(range(6),R):
   v=[(x//3,e,x%3) for e,t in enumerate((l,r))for x in t]
   ok=True
   n=0;w=0
   for j in range(2):
    n0,n1,n2=check(v,j)
    m0,m1,m2=check(v,1-j)
    n+=n0;w+=n2
    if n0+n1>1 or 2*m0+c*n2!=2:ok=False;break
    if c in [0,1] and n1:ok=False;break
    if c==2 and n1 and m0:ok=False;break
   if ok:yield tuple(v)
from itertools import combinations
def each(G,c):
 a,A,M=G
 spans=[list(corners_one(A[i][0],A[i-1][1],c))for i in range(5)]
 if c==2 and (3 in M and 4 in M):return
 for V in product(*spans):
  if c==2:
   if any(any(k==2 for j,e,k in row)and len(row)==2 for row in V):continue
  yield tuple((i+5*j,e,k) for i,row in enumerate(V) for j,e,k in row)
if __name__=='__main__':
 for j,G in enumerate(graphs(5,16)):
  print(j,G)
  for c in range(3):
   V=list(each(G,c));print(' c',c,len(V),V[:1])
