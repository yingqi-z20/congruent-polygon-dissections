from special import *
from collections import Counter
def rank(C,p=101):
 B={}
 for v in C:
  while any(v):
   k=next(i for i,x in enumerate(v) if x)
   if k not in B:B[k]=[x*pow(v[k],-1,p)%p for x in v];break
   v=[(x-v[k]*y)%p for x,y in zip(v,B[k])]
 return len(B)
def test(V):
 C=[[0]*4 for _ in range(10)]
 for j,e,s in V:
  if s not in (0,3):continue
  sig=int(s==3)
  for tau in (0,1):
   i=(j+5*sig-(e!=tau))%10
   C[i][tau+2*sig]+=1
 D=[r+[int(i%5 in (3,4))]for i,r in enumerate(C)]
 F=[[x+y for x,y in zip(C[i],C[i+5])]for i in range(5)]
 E=[r+[int(i in (3,4))]for i,r in enumerate(F)]
 return (rank(C),rank(D),rank(F),rank(E)),C
if __name__=='__main__':
 ct=Counter()
 for V in special(G2):
  a,C=test(V);ct[a]+=1
  if ct[a]==1:print(a,V,C)
 print(ct)
