from cycles import *
from itertools import combinations,product
import functools
P=1009
def styles(tag,m):
 if tag=='c0':
  for a,b in product((0,1),repeat=2):
   for J in combinations((0,1),m-2):
    for E in product((0,1),repeat=m-2):
     yield [(0,0,a),(1,0,b)]+[(j,1,e)for j,e in zip(J,E)]
  return
 if tag=='c1':
  if m==2:
   for a,b in product((0,1),repeat=2):yield [(0,0,a),(1,0,b)]
  elif m==3:
   for a,b in product((0,1),repeat=2):yield [(a,0,b),(a,1,0),(a,1,1)]
  else:yield [(0,1,0),(0,1,1),(1,1,0),(1,1,1)]
  return
 if tag=='34':
  options=[[(j,0),(j,3),(1-j,2)] for j in (0,1)] if m==3 else [[(0,0),(1,0),(0,1),(1,1)]]
 else:
  if m==2:options=[[(0,0),(1,0)]]
  elif m==3:options=[[(0,2),(1,2),(j,1)]for j in (0,1)]
  else:options=[[(0,3),(1,3),(0,2),(1,2)]]
 for w in options:
  for e in product((0,1),repeat=m):yield [(j,s,h)for (j,s),h in zip(w,e)]
def label(S):return (len(S),sum(e==0 for a,b,e in S))
def states(tag):
 return [S for m in sorted(set(x[0] for x in families[tag]))for S in styles(tag,m)]
def coeff(tag,S,t=2,big=False):
 p={'c0':1,'c1':1,'23':2,'24':3,'34':3}[tag]
 ww=[t**k for k in range(4)]
 if big:ww=[t**k for k in [0,1,4,5]]
 M=[[[0]*4 for _ in range(2)]for _ in range(2)]
 for j,s,e in S:
  for sig,tau in product((0,1),repeat=2):
   M[j^sig][tau^e][2*sig+tau]+=ww[p-s if sig else s]
 return M
def connect(a,b):
 return tuple(tuple((x+y)%P for x,y in zip(a[i][0],b[i][1]))+(1,)for i in (0,1))
@functools.lru_cache(None)
def augment(B,R):
 B=list(B)
 for v in R:
  for b in B:
   j=next(i for i,x in enumerate(b)if x)
   if v[j]:v=tuple((x-v[j]*y)%P for x,y in zip(v,b))
  if not any(v):continue
  if len(B)==3:return None
  j=next(i for i,x in enumerate(v)if x);inv=pow(v[j],P-2,P)
  v=tuple((x*inv)%P for x in v)
  B=[tuple((x-b[j]*y)%P for x,y in zip(b,v)) if b[j] else b for b in B]+[v]
  B.sort(reverse=True)
 return tuple(B)
def reach(tag,S,c,rate,f,iters=40):
 G=defaultdict(list)
 for i,x in enumerate(S):
  for j,y in enumerate(S):
   o,q=data(label(x),label(y))
   if f*o+(1-f)*q==2*rate:G[i].append((j,connect(c[i],c[j])))
 B={(i,())for i in range(len(S))}
 seen=set()
 for t in range(iters):
  k=frozenset(B)
  if k in seen:return None,B
  seen.add(k)
  T=set()
  for i,b in B:
   for j,x in G[i]:
    a=augment(b,x)
    if a:T.add((j,a))
  B=T
  if not B:return t+1,B
 return None,B
if __name__=='__main__':
 for tag in families:
  S=states(tag);print('tag',tag,len(S))
  for big in ([False,True]if tag=='24' else[False]):
   c=[coeff(tag,s,2,big)for s in S]
   for r,f in sorted(find(tag)):
    k,b=reach(tag,S,c,r,f)
    print(str(r),str(f),big,'reject '+str(k) if k else 'SURVIVE '+str(len(b)))
