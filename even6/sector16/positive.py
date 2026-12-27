from quarter import *
from pysat.solvers import Solver
def sat(R,W,N,limit=20000):
 def idx(i,j,k):
  if i<0 or j<0 or i+j>N-W:return 0
  return 1+8*((i+j)*(i+j+1)//2+i)+k
 with Solver('cd19')as sol:
  for t in range(N+1):
   for u in range(t+1):
    v=t-u
    for r in R:
     B=[]
     for h,k in r:
      b=idx(u-h if k<4 else u,v-h if k>=4 else v,k)
      if b:B.append(b)
     sol.add_clause(B)
     for a,b in combinations(B,2):sol.add_clause([-a,-b])
  sol.conf_budget(limit);res=sol.solve_limited()
  if res:
   model=set(sol.get_model())
   return [(i,j,k)for i in range(N-W+1)for j in range(N-W+1-i)for k in range(8)if idx(i,j,k)in model]
  return res
if __name__=='__main__':
 for tag,ids,W in [('c1',[0,8,3],1), ('c0',[0,2],1)]:
  if tag=='c0':
   S=[[ (j,s,0)for j in range(2) for s in range(2)],[(j,0,1)for j in range(2)]]
  else:S=[states(tag)[i]for i in ids]
  R=rows(S,W);print(S,R)
  for M in range(3,26):
   a=sat(R,W,M-2);b=sat(R,W,M-1) if a else None
   print(tag,M,len(a) if a else a,len(b)if b else b)
   if a and b:
    if tag=='c1':
     import json
     open('positive43.json','w').write(json.dumps([S,M,a,b]))
    break
