from filter import *
from collections import Counter

def scycles(tag,r,f,strict=True):
 S=states(tag);C=[coeff(tag,s)for s in S]
 G=defaultdict(list)
 for i,x in enumerate(S):
  for j,y in enumerate(S):
   o,q=data(label(x),label(y))
   if f*o+(1-f)*q==2*r:G[i].append((j,connect(C[i],C[j])))
 for start in range(len(S)):
  def rec(L,b):
   for j,row in G[L[-1]]:
    if j<start:continue
    a=augment(b,row) if strict else b
    if a is None:continue
    if j==start:yield tuple(L),[S[k]for k in L]
    elif j not in L:yield from rec(L+[j],a)
  yield from rec([start],())

def xrows(seq):
 rows=set()
 for x,y in zip(seq,seq[1:]+seq[:1]):
  for j,k in product([0,1],repeat=2):
   G=[]
   for side,s in enumerate((x,y)):
    for m,u,e in s:
     h=j^m; tau=e^side
     ne=k^side
     z=ne*4+tau+2*h
     G.append((u^h,z))
   rows.add(tuple(sorted(G)))
 return sorted(rows)
@functools.lru_cache(None)
def legal(rows,pred=0):
 ans=[]
 for i in range(256):
  if all(sum((pred if t else i)>>j&1 for t,j in row)==1 for row in rows):ans.append(i)
 return ans
def test(seq,k=4,full=False):
 rows=tuple(xrows(seq));idx={};cnt=0
 def nextxy(a,b):
  nonlocal cnt
  cnt+=1
  if a+b>k:return dict(idx)
  g=a+b
  p=idx.get((a-1,b),0)&15 | idx.get((a,b-1),0)&240
  for v in legal(rows,p):
   if full and g==k and v:continue
   idx[a,b]=v
   val=nextxy(a+1,b-1) if b else nextxy(0,g+1)
   if val:return val
  return None
 return nextxy(0,0)
if __name__=='__main__':
 tag='c1'
 for r,f in sorted(find(tag)):
  a=list(scycles(tag,r,f))
  for k in range(4):
   pre=len(a)
   a=[(p,v)for p,v in a if test(v,k)]
   print(str(r),str(f),k,'cycles',pre,'ok',len(a),'first',a[0][0] if a else '')
   if not a:break
