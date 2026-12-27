from verify_orbp import *
from porbq import search
from prad import search as radial
from orbcad import search as orbcad
from math import pi,cos,sin,gcd
from time import monotonic
from functools import lru_cache
import cmath

class Region:
 def __init__(self,K,L):
    self.K=K;self.L=L
    S=self.pts={}
    for i,(r,_)in enumerate(L):
       for j in range(i):
          s=L[j][0];p=K.cross(r,s)
          if p:
             mask=0
             for k,(u,_)in enumerate(L):
                t=K.test(u,p)
                if t<0:break
                if not t:mask|=1<<k
             else:S[p]=mask
    assert S
    self.strict=sum((not t)<<i for i,(r,t)in enumerate(L))
    v=self.strict
    for h in S.values():v&=h
    assert not v
    self.C=tuple(tuple(map(sum,zip(*q)))for q in zip(*S))
    self.memo={}
 def classify(self,r,closed):
    z=self.memo.get((r,closed))
    if z is not None:return z
    p=n=t=False;f=self.strict
    for x,b in self.pts.items():
       a=self.K.test(r,x)
       if a>0:p=True
       elif a<0:n=True
       else:t=True;f&=b
    if t and not f:
       if closed:p=True
       else:n=True
    assert p or n
    z=int(p)-int(n)
    self.memo[r,closed]=z
    return z
 def split(self,r,t):
    return Region(self.K,self.L+[(r,t)]),Region(self.K,self.L+[(tuple(map(neg,r)),not t)])
def cover(K,a,b,limit=10000):
 n=K.n
 P=Packing(n,a,b)
 R=[cmath.exp(2j*pi*i/n)for i in range(n)]
 H=cos(pi/n)
 T=2*R[1].real
 def value(v):
    r=0.
    for h in reversed(v):r=r*T+h
    return r
 def point(x):return complex(value(x[0]),value(x[1])/(2*R[1].imag))/value(x[-1])
 def trace(ell,q,d,exact):
    A=(1-2e-9)*R[ell]
    def go(q0,z,k,depth,word,f):
        must=0;may=1<<k;req=[]
        for j in range(n):
            if j==k:continue
            if exact is None:
                u=z*R[j]+q0
                inside=all((u*t).real>-H for t in R)
            else:inside=all(K.test(r,exact)>=int(not t)for r,t in K.slot(ell,word,j))
            if not inside:continue
            may|=1<<j
            if depth:
                p,v=go(q0.conjugate(),z+(q0-q0.conjugate())*R[-j],j,depth-1,word+digits[j],1-f)
                if not p:return 0,v
                if p==2:may^=1<<j;req.append((j,v))
                if p==1:must|=1<<j;req.append((j,v))
        def states(t,m):return int(P.possible(f,t,m&~(1<<k)))+2*int(P.possible(f,t|1<<k,m))
        S=states(must,may)
        for i in range(len(req)-1,-1,-1):
           j,v=req[i];h=must&~(1<<j);w=may|1<<j
           if states(h,w)==S:must=h;may=w;req.pop(i)
        return S,[word]+sum([z[1] for z in req],[])
    p,h=go(q,A-q,0,d,'+',0)
    if not p:return h
    v,g=go(q.conjugate(),A-q.conjugate(),0,d,'-',1)
    if not v:return g
    if not (p&1 and v&2 or p&2 and v&1):return h+g

 def placed(q,depth):
    switch=[
       (search,(1,1,16,3,3)),(search,(1,3,30,4,4,1)),(search,(1,4,36,5,5,-1)),
       (search,(1,9,80,6,5)),(radial,(1,8,50,6,5,1)),(orbcad,(1,1,3,1000,6,3,0)),
       (orbcad,(1,1,3,1000,6,3,1)),(orbcad,(1,1,3,1000,6,3,2)),
       (orbcad,(1,1,3,1000,6,3,-2)),(radial,(9,20,70,6,4,1)),(orbcad,(1,1,4,1000,6,2,0)),
       (orbcad,(1,1,4,1000,6,2,1)),(orbcad,(1,1,4,1000,6,2,2)),
       (orbcad,(1,1,4,1000,6,2,-2)),(orbcad,(2,4,3,1000,6,2,1)),
    ]
    solver,args=switch[depth]
    for h,rows in solver(n,a,b,q,*args):
        sites=[]
        for row in rows:
            j=0;v=[0]*n
            for mv in row:
                if mv>=12:
                    j=(j+mv-11)%n
                    continue
                f=(mv>>1)&1
                t=mv>>2
                k=(t+1+(mv&1))%3
                l=(j+(1-2*f)*(P.angles[k]-P.angles[t]))%n
                if f:v[j]+=1;v[l]-=1
                j=l
            w=tuple(x-v[-1]for x in v[:-1])
            sites.append((w,j))
        yield h,'sites',sites
 def scheck(c,ell,mark,S):
    C=c.C;want=Counter();memo={}
    def obs(ell,w,j):
        if (w,j) not in memo:
            ins=[];out=[]
            for r,t in K.slot(ell,w,j):
                h=c.classify(r,t)
                if h<0:
                    memo[w,j]=-1,(),()
                    return -1
                if not h:
                    if K.test(r,C)>=int(not t):ins.append((r,t))
                    else:out.append((r,t))
            memo[w,j]=int(not(ins or out)),ins,out
        return memo[w,j][0]
    if P.blocked(ell,S,obs,5000):return Counter()
    def probe(ell,w,j):
        z=obs(ell,w,j)
        if z:return z
        return -1 if memo[w,j][2]else 1
    if not P.blocked(ell,S,probe,5000):return None
    for w,j in S:
        if probe(ell,w,j)<0:continue
        want.update(memo[w,j][1])
        for T in P.options(w,j):
            negs=[];can=True
            for v,k in T:
                z=obs(ell,v,k)
                if z<0:can=False;break
                if not z:negs.extend(memo[v,k][2])
            if can and negs:
                for r in negs:want[r]+=1/len(negs)
    if not want:return None
    return want
 def locate(c,prev=None):
    C=c.C;pt=point(C)
    def check(ell,V):
        memo={};want=Counter();V=set(V)
        def obs(ell,w,j):
           inside=True;h=[];z=False
           for r,t in K.slot(ell,w,j):
               a=c.classify(r,t)
               if a<0:
                  memo[w,j]=None
                  return -1
               if not a:
                  inside=False;h.append((r,t))
                  if K.test(r,C)<int(not t):z=True
           memo[w,j]=h,z
           return int(inside)
        if P.graph(ell,V,obs):return Counter()
        def probe(ell,w,j):
            if (w,j)not in memo:obs(ell,w,j)
            if memo[w,j] is None:return -1
            h,z=memo[w,j]
            if z:
                for r,t in h:
                    if K.test(r,C)<int(not t):want[r,t]+=1
                return -1
            if w+digits[j]in V:
                for r,t in h:want[r,t]+=1
            return 1
        if P.graph(ell,V,probe):
            assert want
            return want
    if prev:
        u=check(*prev) if len(prev)==2 else scheck(c,*prev)
        if u is not None:return prev,u
    for depth in range(5):
        cand=[]
        if depth>=1:
            for x in placed(pt,depth-1):
                u=scheck(c,*x)
                if u is None:continue
                if not u:return x,u
                cand.append((x,u))
                if len(u)<=2:return x,u
            if cand:return min(cand,key=lambda z:len(z[1]))
        if depth>=3:continue
        for ell in range(n):
            V=trace(ell,pt,depth,None)
            if not V:continue
            u=check(ell,V)
            if u is None:continue
            if not u:return (ell,V),u
            cand.append(((ell,V),u))
            if len(cand)>=3 and min(len(z[1])for z in cand)<3:break
        if cand:return min(cand,key=lambda z:len(z[1]))
    for depth in range(4,15):
      for x in placed(pt,depth):
        u=scheck(c,*x)
        if u is not None:return x,u
    raise RuntimeError(('miss',pt,C))
 H0=Counter();out=[];start=monotonic()
 def walk(c,dep=0,prev=None):
    H0['nodes']+=1
    if H0['nodes']%100==0:print('step',n,a,b,dep,H0,point(c.C),round(monotonic()-start,2),flush=True)
    if H0['nodes']>limit:raise RuntimeError
    pr,w=locate(c,prev)
    if not w:
      H0['leaves']+=1;H0['depth']=max(H0['depth'],dep);H0['stars']=max(H0['stars'],len(pr[-1]))
      out.append(pr)
      return
    u=max(w,key=w.get)
    out.append((*u[0],u[1]))
    l,r=c.split(*u)
    if K.test(u[0],c.C)>=int(not u[1]):walk(l,dep+1,pr);walk(r,dep+1)
    else:walk(l,dep+1);walk(r,dep+1,pr)
 walk(Region(K,list(K.initial(b))))
 print('done',n,a,b,H0,round(monotonic()-start,3),flush=True)
 return out
def run(n,args):
  K=Field(n);result=[]
  for b in range(2,n//2+1):
    for a in range(1,b):
      fn=Path(f'orbp-{n}-{a}-{b}.json')
      if not fn.exists():
         if args and f'{a}-{b}' not in args:continue
         try:t=cover(K,a,b)
         except Exception as e:
             print('fail',n,a,b,e,flush=True);continue
         fn.write_text(json.dumps(t,separators=(',',':')))
      result.append([a,b,json.loads(fn.read_text())])
  if len(result)==(n//2)*(n//2-1)//2:
    Path(f'orb-prime-{n}.json.gz').write_bytes(gzip.compress(json.dumps(result,separators=(',',':')).encode(),mtime=0))
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2:])
