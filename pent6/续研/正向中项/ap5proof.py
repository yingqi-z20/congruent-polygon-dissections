from qphi import *
from time import monotonic
from pysat.solvers import Solver
from functools import lru_cache
from pathlib import Path
import sys
co=[(2,0),(-1,1),(0,-1),(0,-1),(-1,1)]
g=[(0,0),(1,-2),(-3,1),(3,-1),(-1,2)]
@lru_cache(300000)
def bound(w):
    nums,den=(phi,1)
    for k in range(5):
       b=zero
       for j,h in enumerate(w):
           if h:b=add(b,scale(g[(k-j)%5],h))
       if sign(b)>=0:continue
       a=add(phi,co[k])
       if a==zero:return (zero,1)
       b=neg(b)
       if sign(sub(scale(a,den),mul(b,nums)))>=0:continue
       nums,d=normalized((a,b));den=d[0]
    return nums,den
def beta(b):return ap(b[0])/b[1]
def nb(w,j,h):
    return tuple(x+h*(int(j==i)-int(j==4)) for i,x in enumerate(w))
O=(0,0,0,0)
def graph(s,dep,U=.0,L=.0,starts=(O,),soft=False):
    # Each exact-cover row is enforced only for w lying inside for all lambda below U.
    # Each variable is allowed whenever its occupied points may all be inside for lambda above L.
    def possible(w):return beta(bound(w))>L+1e-8
    def need(w):return beta(bound(w))+1e-8>=U and possible(w)
    q=[w for w in starts if need(w)];seen=set(q);centers=[]
    for d in range(dep+1):
       nxt=[];centers.extend(q)
       if d==dep:break
       for w in q:
           for j in range(5):
              for h in (-1,1):
                 v=nb(w,j,h)
                 if v not in seen and need(v):nxt.append(v);seen.add(v)
       q=nxt
    return centers
def encode(s,centers,L=.0,soft=False):
    solver=Solver(name='cadical195')
    code={};tags=[];row={}
    def possible(w):return beta(bound(w))>L+1e-8
    def val(z):
       if z not in code:
          code[z]=len(code)+1
          tags.append(z)
       return code[z]
    for w in centers:
       if soft:tags0=val(w)
       for j in range(5):
          a=[]
          for h in (-1,1):
             v=nb(w,j,h)
             if possible(v):a.append(val((v,j,-h)))
             for d in (-s,s):
                k=(j+d)%5
                if possible(nb(w,k,h)):a.append(val((w,k,h)))
          row[w,j]=a
          solver.add_clause(a+([-tags0]if soft else []))
          for l,r in combinations(a,2):solver.add_clause([-l,-r])
    return solver,code,tags,row
def test(s,L,U,depth,cap=30000,core=False):
    t0=monotonic()
    centers=graph(s,depth,U,L)
    solver,code,tags,row=encode(s,centers,L,core)
    assumptions=[code[w]for w in centers]if core else []
    solver.conf_budget(cap)
    ans=solver.solve_limited(assumptions=assumptions)
    print(s,L,U,depth,len(centers),len(tags),ans,round(monotonic()-t0,2),solver.accum_stats()['conflicts'],flush=True)
    if ans is False and core:
       c=solver.get_core();n=len(c)
       for k in range(15):
          solver.conf_budget(cap)
          if solver.solve_limited(assumptions=c) is not False:break
          c=solver.get_core()
          if len(c)==n:break
          n=len(c)
       print('core',n,'upper',min(beta(bound(tags[h-1]))for h in c),flush=True)
       import json
       Path(f'ap5core{s}-{L}.json').write_text(json.dumps([tags[i-1]for i in c],separators=(',',':')))
    solver.delete()
if __name__=='__main__':
    s,L,U,d,c=sys.argv[1:]
    test(int(s),float(L),float(U),int(d),core=int(c))
