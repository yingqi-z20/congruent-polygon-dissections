from c43 import *
def possibilities(S):
 W={label(s)for s in S}
 pairs={data(x,y)for x,y in product(W,repeat=2)}
 out=set()
 for (o,q),(a,b) in combinations(pairs,2):
  h=o-q-a+b
  if not h: continue
  f=F(b-q,h);r=(f*o+(1-f)*q)/2
  if 0<f<=F(1,2) and 1<r<2 and r!=F(3,2):
   out.add((r,f))
 return sorted(out)
if __name__=='__main__':
 for tag in ['c0','c1','23','24','34']:
  S=U(tag);P=possibilities(S)
  print('STYLES',tag,len(S),'pairs',len(P),flush=True)
  for big in ([False,True] if tag=='24' else [False]):
   C=[coeff(tag,s,2,big) for s in S]
   for r,f in P:
    k,B=reach(tag,S,C,r,f)
    if not k:print(str(r),str(f),'survive',len(B),flush=True)
