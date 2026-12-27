from first import *
from model3 import other
from itertools import product
from functools import lru_cache
import sys
def equal():
 for src,V,es in product(range(2),product(range(2),repeat=2),product(range(2),repeat=3)):
  yield [(j^int(x==0),2*x,es[j])for j,x in enumerate(V)]+[(src,1,es[2])]
def rows(seq,W):
 out=set()
 for x,y in zip(seq,seq[1:]+seq[:1]):
  for side,frac in product((0,1),repeat=2):
   vals=[]
   for swap,S in enumerate((x,y)):
    for j,s,e in S:
     neg=side^j;tau=swap^e
     vals.append((W-s if neg else s,(frac^swap)*4+neg*2+tau))
   out.add(tuple(sorted(vals)))
 return tuple(sorted(out))
@lru_cache(None)
def opts(R,pr):
 ans=[]
 for z in range(256):
  if all(sum(((pr[h-1] if h else z)>>i)&1 for h,i in row)==1 for row in R):ans.append(z)
 return ans
def solve(R,W,N,exact=False,limit=3000):
 A={};count=0
 def go(i,j):
  nonlocal count
  if i+j>N:return dict(A)
  count+=1
  if count>limit:raise TimeoutError
  P=tuple((A.get((i-k,j),0)&15)|(A.get((i,j-k),0)&240) for k in range(1,W+1))
  for z in opts(R,P):
   if exact and i+j>N-W and z:continue
   A[i,j]=z
   sol=go(0,i+1) if j==0 else go(i+1,j-1)
   if sol:return sol
  return None
 try:return go(0,0)
 except TimeoutError:return 'out'
def search(S,d,W):
 seen=set();counter=Counter()
 for seq in product(S,repeat=d):
  if sum(map(len,seq))!=3*d:continue
  C=[*seq,*map(other,seq)]
  R=rows(C,W)
  if R in seen:continue
  seen.add(R)
  for i in range(6):
   v=solve(R,W,i)
   if not v:counter[i]+=1;break
  else:
   counter['yes']+=1
   for M in range(3,10,3):
    a=solve(R,W,M-2,True)
    if not a:continue
    b=solve(R,W,M-1,True)
    if a and b and 'out' not in (a,b):
     print('SAT',W,M,seq,a,b);return True
 print('states',len(S),'d',d,'freq',counter,'rows',len(seen))
if __name__=='__main__':
 search(list(equal()),2,2)
