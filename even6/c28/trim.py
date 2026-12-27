from grid import *
from collections import defaultdict
eps=1e-8
def trim(m,d,a=1):
 h=m.r[1:]+m.r[:1];T=tan(pi/28)
 proj=[(cos(j*pi/14),sin(j*pi/14))for j in range(1,14)]
 cache={}
 def sect(g,t):
  k=g<7,round(t,8)
  if k in cache:return cache[k]
  W=[0.]+[max(0.,min((u-c*t)/s for c,s in proj)) if abs(t)<u+eps else 0. for u in h]
  z=[]
  for j,(l,r) in enumerate(zip(W,W[1:])):
   if r<l+eps:continue
   if ((len(h)-j)%2==0)==(g<7) or (j+1<len(h) and abs(abs(t)-h[j])<eps):z.extend([(-r,-l),(l,r)]if l else [(-r,r)])
  cache[k]=z
  return z
 M=[{}for g in range(11)]
 E=[[]for g in M]
 for g,f in enumerate(m.h.values()):
  for k,t in f.items():M[g][k]=t,[(-abs(t)*T,abs(t)*T)]
 for u,v,z in m.shifts:E[u].append((v,z));E[v].append((u,-z))
 for step in range(d):
  L=[{}for _ in M]
  for g,S in enumerate(M):
   for t,P in S.values():
    for k,w in E[g]:
     x=t+w.real;y=w.imag
     for r,s in sect(k,x):
      for a0,b in P:
       l=max(r,a0+y);u=min(s,b+y)
       if u>l+eps:L[k].setdefault(round(x,9),(x,[]))[1].append((l,u))
  for g,S in enumerate(L):
   for k,(t,p)in S.items():
    if k in M[g]:p+=M[g][k][1]
    q=[]
    for u,v in sorted(p):
     if q and u<=q[-1][1]+eps:q[-1]=(q[-1][0],max(v,q[-1][1]))
     else:q.append((u,v))
    M[g][k]=t,q
 for _ in range(a):m.grow()
 for g in m.h:
  for k,(t,p)in M[g].items():m.h[g][k]=t
 m.parts=M
 return m

if __name__=='__main__':
 d,a,*arg=map(int,sys.argv[1:]);show(trim(get(*arg),d,a))
