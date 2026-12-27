from special import *
def marg(V):
 C=[[[0]*4 for i in range(10)]for h in range(4)]
 for j,e,s in V:
  for sig,tau in product(range(2),repeat=2):
   i=(j+5*sig-(e!=tau))%10;h=3-s if sig else s
   C[h][i][tau+2*sig]+=1
 def solve(L,g):
  if g==4:return L
  b=[2*(g+1)-sum(q*r for h in range(1,g+1) for q,r in zip(C[h][i],L[-h]))for i in range(10)]
  if min(b)<0:return
  for v in product(range(2*g+3),repeat=4):
   if 6*(v[0]+v[1])+4*(v[2]+v[3])!=sum(b):continue
   if any(sum(q*r for q,r in zip(C[0][i],v))!=z for i,z in enumerate(b)):continue
   w=solve(L+[v],g+1)
   if w:return w
 return solve([],0)
if __name__=='__main__':
 for i,V in enumerate(special(G2)):
  a=marg(V)
  if a:print(V,a);break
  if i>=10:print('no through',i);break
