from anyratio import *
from math import comb
from sympy import Matrix
def ratest(S,W,x=-1,l=1):
 R=rows(S,W)
 A=[]
 for r in R:
  for a in range(l+1):
   v=[0]*(4*(l+1))+[int(a==0)]
   for h,k in r:
    for j in range(min(a,h)+1):
     v[(a-j)*4+k%4]+=comb(h,j)*x**(h-j)
   A.append(v)
 M=Matrix(A)
 return M.rank()==M[:,:-1].rank()
if __name__=='__main__':
 for tag,W in [('c0',1),('c1',1),('23',2),('24',3),('24',5),('24',7)]:
  C=list(cycles(tag,F(4,3)))
  if W>3:C=[(f,p,[[(j,s+W-3 if s else s,e) for j,s,e in v] for v in S]) for f,p,S in C]
  print(tag,W,len(C),flush=True)
  for l in [0,1,2]:
   C=[(f,p,S)for f,p,S in C if ratest(S,W,-1,l)]
   print(l,len(C),[p for f,p,S in C][:5],flush=True)
