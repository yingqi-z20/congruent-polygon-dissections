from c43 import *
from positive import sat
from pysat.solvers import Solver
def corner(R,W,H):
 def idx(i,j,k):
  if j<0 or i-j<W:return 0
  return 1+8*(i*(i+1)//2+j)+k
 with Solver('cd19')as sol:
  for i in range(H+1):
   for j in range(i+1):
    for r in R:
     B=[]
     for h,k in r:
      b=idx(i+h if k<4 else i,j if k<4 else j-h,k)
      if b:B.append(b)
     sol.add_clause(B)
     for a,b in combinations(B,2):sol.add_clause([-a,-b])
  return sol.solve()
def original(R,W,H):
 def idx(i,j,k):
  if i<0 or j<0:return 0
  return 1+8*((i+j)*(i+j+1)//2+i)+k
 with Solver('cd19')as sol:
  for i in range(H+1):
   for j in range(H+1-i):
    for r in R:
     B=[]
     for h,k in r:
      b=idx(i-h if k<4 else i,j if k<4 else j-h,k)
      if b:B.append(b)
     sol.add_clause(B)
     for a,b in combinations(B,2):sol.add_clause([-a,-b])
  return sol.solve()

if __name__=='__main__':
 for tag,W in [('c0',1),('c1',1),('23',2),('24',3),('24',5),('24',7)]:
  if W>3:scale=lambda Z:[[(j,w if w==0 else w+W-3,e)for j,w,e in s]for s in Z]
  else:scale=lambda Z:Z
  C={rows(scale(Z),W):p for f,p,Z in cycles(tag,F(4,3))}
  print(tag,W,'styles',len(C))
  cnt=Counter()
  for R,p in C.items():
   for H in range(0,4*W+12):
    if not corner(R,W,H):cnt['c',H]+=1;break
    if not original(R,W,H):cnt['o',H]+=1;break
   else:cnt['ok']+=1;print('survives',p)
  print(cnt)
