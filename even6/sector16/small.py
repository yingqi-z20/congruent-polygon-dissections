from corn43 import *
from der import *
def corner2(R,W,pts):
 ids={}
 def idx(i,j,k):
  if j<0 or i-j<W:return 0
  return ids.setdefault((i,j,k),len(ids)+1)
 with Solver('cd19')as sol:
  for i,j in pts:
   for r in R:
    B=[]
    for h,k in r:
     b=idx(i+h if k<4 else i,j if k<4 else j-h,k)
     if b:B.append(b)
    sol.add_clause(B)
    for a,b in combinations(B,2):sol.add_clause([-a,-b])
  return sol.solve()
if __name__=='__main__':
 for tag,W in [('c0',1),('c1',1),('23',2),('24',3),('24',5),('24',7),('24',9)]:
  C=list(cycles(tag,F(4,3)))
  if W>3:C=[(f,p,[[(j,s+W-3 if s else s,e) for j,s,e in v] for v in S]) for f,p,S in C]
  print(tag,W,len(C),flush=True)
  C=[(f,p,S)for f,p,S in C if ratest(S,W,-1,1)]
  if W==1:C=[(f,p,S) for f,p,S in C if test(S,1)]
  print('rank+first',len(C),flush=True)
  for pts in [[(0,0),(W,0)],[(W,W)],[(1,0),(W-1,0)],[(W,1),(W,W-1)],[(i,j)for i in range(W+1)for j in range(i+1)]]:
   if not C:break
   C=[(f,p,S)for f,p,S in C if corner2(rows(S,W),W,pts)]
   print(pts[:4],len(C),[p for f,p,S in C][:5],flush=True)
