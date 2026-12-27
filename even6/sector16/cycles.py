from itertools import product
from fractions import Fraction as F
from collections import defaultdict
families={
 'c0':[(m,l)for m in (2,3,4)for l in range(m+1)],
 'c1':[(2,0),(2,1),(2,2),(3,1),(3,2),(4,2)],
 '23':[(m,l)for m in (2,3)for l in range(m+1)],
 '24':[(m,l)for m in (2,4)for l in range(m+1)],
 '34':[(m,l)for m in (3,4)for l in range(m+1)]}
def data(x,y):
 m,l=x;n,r=y
 return l+n-r,m-l+r
def valid(seq):
 oq=[data(x,y)for x,y in zip(seq,seq[1:]+seq[:1])]
 t=F(sum(x[0]for x in seq),len(seq))
 if t<=2 or t>=4 or t==3:return None
 if any(o==q for o,q in oq):return None
 a={F(t-q,o-q)for o,q in oq}
 if len(a)!=1:return None
 f=a.pop()
 if not 0<f<=F(1,2):return None
 return t/2,f
def find(tag):
 S=families[tag];res=defaultdict(list)
 for i,x in enumerate(S):
  def rec(seq,left,f=None):
   if len(seq)>=2:
    key=valid(seq)
    if key:res[key].append(seq)
   for z in left:
    o,q=data(seq[-1],z)
    if o==q:continue
    w=seq+[z]
    if not f and len(seq)>=2:
     O,Q=data(seq[0],seq[1])
     if (O,Q)!=(o,q):
      if O-Q==o-q:continue
      g=F(q-Q,O-Q-o+q)
      if not 0<g<=F(1,2):continue
      t=g*o+(1-g)*q
      if t<=2 or t>=4 or t==3:continue
      rec(w,[a for a in left if a!=z],(g,t));continue
    if f and f[0]*o+(1-f[0])*q!=f[1]:continue
    rec(w,[a for a in left if a!=z],f)
  rec([x],S[i+1:])
 return res
if __name__=='__main__':
 for tag in families:
  D=find(tag)
  print('CATEGORY',tag,'keys',len(D),'cycles',sum(map(len,D.values())))
  for k,v in sorted(D.items()):print(str(k[0]),str(k[1]),len(v),v[:2])
