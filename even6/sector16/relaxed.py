from pysat.solvers import Solver
from itertools import product,combinations

def solve(pattern,w,N,cap=2,lim=100000):
 V={}
 def idx(i,j,k,f):
  if i<0 or j<0 or i+j>N-w:return []
  return [V.setdefault((i,j,k,f,l),len(V)+1)for l in range(cap)]
 with Solver('cd19') as sol:
  for i in range(N+1):
   for j in range(N+1-i):
    for side in range(2):
     row=[]
     for b,v in pattern:
      for k in range(2):
       f=side^b^k;h=w-v if k else v
       row.extend(idx(i if f else i-h,j-h if f else j,k,f))
     for subset in combinations(row,cap+1): sol.add_clause([-x for x in subset])
     if len(row)<cap:return False
     for subset in combinations(row,len(row)-cap+1): sol.add_clause(subset)
  sol.conf_budget(lim)
  z=sol.solve_limited()
  if z:
   m=set(sol.get_model())
   K={a[:-1] for a in V}
   return {a:sum(V[*a,l]in m for l in range(cap))for a in K if any(V[*a,l]in m for l in range(cap))}
  return z
if __name__=='__main__':
 for pattern,w in [([(0,0),(1,0),(0,1)],1), ([(0,0),(1,0),(0,1)],2), ([(0,0),(0,3),(1,2)],3), ([(0,0),(0,3),(0,1)],3)]:
  print(pattern,w)
  for cap in (1,2):
   for M in range(3*((2*w+2)//3),34,3):
    a=solve(pattern,w,M-2,cap)
    b=solve(pattern,w,M-1,cap)
    print(cap,M,len(a)if a else a,len(b)if b else b,flush=True)
    if a and b: break
