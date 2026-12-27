from pysat.solvers import Solver
from itertools import combinations
from functools import lru_cache
import sys,time,cmath
r=cmath.exp(2j*cmath.pi/5)
O=(0,)*8
def shift(w,j,f):
    return tuple(-x-(int(j==i%4)-int(j==4)) if i//4==f else -x for i,x in enumerate(w))
def solve(s,b,v,depth=2,cap=3000,root=1,verbose=False,core=False):
    h=[r**-j*v for j in range(4)]+[r**-j*v.conjugate()for j in range(4)]
    @lru_cache(None)
    def inside(w):
      z=(-1)**sum(w)*root*(1-1e-7)+sum(x*k for x,k in zip(h,w));return min((z*r**j).real for j in range(5))>-(-r**2).real
    def step(w,j,f):return (1-w[0],)+shift(w[1:],j,f)
    @lru_cache(None)
    def ins(w):
       z=(-1)**w[0]*root*(1-1e-8)+sum(x*k for x,k in zip(h,w[1:]));return min((z*r**j).real for j in range(5))>r.real-5**.5/2
    o=(0,)+O
    q=[o];seen={o};C=[]
    for k in range(depth+1):
       C+=q
       if k==depth:break
       nxt=[]
       for w in q:
        for j in range(5):
         for f in range(2):
            z=step(w,j,f)
            if z not in seen and ins(z):nxt.append(z);seen.add(z)
       q=nxt
    var={};sites={};clauses=[]
    def option(w,j,f):
       m=(w,j,f)
       if m in var:return var[m]
       x=var[m]=len(var)+1
       for z in [(w,(j-s)%5),(w,(j+s)%5),(step(w,j,f),(j+b*(1-2*f))%5)]:
          sites.setdefault(z,[]).append(x)
       return x
    for w in C:
      for z in range(5):
        a=[]
        for f in range(2):
          i=(z-b*(1-2*f))%5
          q=step(w,i,f)
          if ins(q):a.append(option(q,i,f))
          for j in ((z-s)%5,(z+s)%5):
             if ins(step(w,j,f)):a.append(option(w,j,f))
        clauses.append(a)
    for row in sites.values():
       for i,j in combinations(row,2):clauses.append([-i,-j])
    with Solver(name='cadical195',bootstrap_with=clauses)as o:
       o.conf_budget(cap);ans=o.solve_limited()
       if verbose:print('input',s,b,v,root,depth,'centers',len(C),'clauses',len(clauses),'conflicts',o.accum_stats()['conflicts'],ans,flush=True)
       return ans
if __name__=='__main__':
 for l in open('ap10deepmiss'):
    s,b,x,y=map(float,l.split())
    s,b=int(s),int(b)
    for d in range(1,int(sys.argv[1])+1):
       if solve(s,b,x+1j*y,d,verbose=True) is False:break
