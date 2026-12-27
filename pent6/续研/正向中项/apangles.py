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

def move(w,j,d,sign=1):
    return nb(w,(j-A*d)%5,F*d*sign)
import subprocess,json,gzip,random
# h_j = t r^{-j}
@lru_cache(300000)
def neighbors(s,z):
    w,j=z
    for_label=[]
    for h in [-1,1]:
       for k in [j,(j+s)%5,(j-s)%5]:
          t=move(w,k,h,-1 if k==j else 1)
          if k==j:for_label.append((t,(t,j,h)))
          else:for_label.append((t,(w,k,h)))
    return tuple(for_label)
def formula(s,Z,L):
    tri={};rows=[];pairs=set();sites={}
    for z in Z:
        row=[]
        for v,c in neighbors(s,z):
            if beta(bound(v))<=L+1e-8:continue
            if c not in tri:
                k=tri[c]=len(tri)+1
                w,j,h=c
                for zz in [(w,(j-s)%5),(w,(j+s)%5),(move(w,j,h),j)]:
                    for u in sites.setdefault(zz,[]):pairs.add((-u,-k))
                    sites[zz].append(k)
            row.append(tri[c])
        rows.append(row)
    return len(tri),rows+sorted(pairs)
def build(s,depth,L,U):
    centers=graph(s,depth,U,L)
    return [(w,j)for w in centers for j in range(5)]
def save_cnf(n,clauses):
    with open('ap54.cnf','w')as f:
        print('p cnf',n,len(clauses),file=f)
        for c in clauses:print(*c,0,file=f)
def cadical(s,Z,L,cap=100000,plain=False):
    n,clauses=formula(s,Z,L)
    if []in clauses:return [Z[clauses.index([])]],[]
    save_cnf(n,clauses)
    p=subprocess.run(['./apcadical','-q','--lrat','--no-binary']+(['--plain']if plain else[])+['-c',str(cap),'ap54.cnf','ap54.lrat'],stdout=subprocess.DEVNULL)
    if p.returncode!=20:return None
    d={}
    with open('ap54.lrat')as f:
        for x in f:
           if ' d 'in x:continue
           a=list(map(int,x.split()))
           assert a[-1]==0
           j=a.index(0)
           d[a[0]]=a[1:j],a[j+1:-1]
           if j==1:break
    assert j==1
    N=len(clauses)
    need={a[0]};stack=[a[0]]
    while stack:
        i=stack.pop()
        if i<=N:continue
        for h in d[i][1]:
           if h<0:raise RuntimeError('RAT, use plain')
           if h not in need:need.add(h);stack.append(h)
    idx={i:i for i in need if i<=N}
    proof=[]
    for i in sorted(need):
        if i<=N:continue
        row,h=d[i];idx[i]=N+len(proof)+1
        proof.append([row,[idx[t]for t in h]])
    core=[Z[i]for i in range(len(Z))if i+1 in need]
    return core,proof
def narrow(s,Z,L):
    B=None;U=(phi,1)
    for z in Z:
        qw=bound(z[0])
        if beta(qw)<beta(U):U=qw
        for t,_ in neighbors(s,z):
            q=bound(t)
            if beta(q)<=L+1e-8 and (B is None or beta(q)>beta(B)):B=q
    assert B is not None
    return B,U
def proof(s,depth,L,U,cap=30000,source=None,plain=False):
    t0=monotonic(); Z=build(s,depth,L,U)if source is None else source
    print('try',s,L,U,depth,len(Z),flush=True)
    best=None
    for k in range(6):
       ans=cadical(s,Z,L,cap,plain)
       if not ans:
          print('miss',round(monotonic()-t0,2),flush=True)
          return best
       W,pr=ans
       B,U=narrow(s,W,L)
       print('trim',len(W),len(pr),beta(B),beta(U),round(monotonic()-t0,2),flush=True)
       b0,u0=narrow(s,Z,L)
       if not best or beta(u0)>beta(best[1])+1e-8 or (beta(u0)>=beta(best[1])-1e-8 and len(pr)<len(best[3])):best=(b0,u0,Z,pr)
       if len(W)==len(Z):break
       if k<5:Z=W
    return best
def save(ans,name):
    Path(name).write_bytes(gzip.compress(json.dumps(ans,separators=(',',':')).encode(),mtime=0))
def run(s,L,U,dep,plain):
    ans=proof(s,dep,L,U,plain=plain)
    if ans:save(ans,f'ap5-t-{s}-{L}.json.gz')
from glob import glob
def existing(s):
    out=[]
    for fn in glob(f'apangle-{A}-t-{s}-*.json.gz'):
        data=json.loads(gzip.decompress(Path(fn).read_bytes()))
        B,U,Z,pr=data
        Z=[(tuple(w),j)for w,j in Z]
        b,u=narrow(s,Z,beta(B))
        assert beta(b)<=beta(B)+1e-7
        out.append([B,u,Z,pr])
    return out
def complete(s,L=0.0):
    t=monotonic()
    ans=[]
    X=existing(s)
    while L<ap(phi)-1e-8:
        more=[a for a in X if beta(a[0])<=L+1e-8 and beta(a[1])>L+1e-8]
        if more:
           a=max(more,key=lambda a:beta(a[1]))
           ans.append(a)
           L=beta(a[1])
           print('skip',s,L,flush=True);continue
        dep=next(d for l,d in [(.8,1),(.6,2),(.4,3),(.33,4),(.27,5),(.21,6),(.17,7),(.1,8),(0.,9)]if L>=l)
        for D in range(0,8):
            a=proof(s,D,L,L,cap=30000,plain=True)
            if a:break
        if not a:
            print('STOP',s,L,flush=True)
            break
        B,U,Z,pr=a
        _,u=narrow(s,Z,beta(B))
        a=(B,u,Z,pr)
        assert beta(B)<L+1e-8 and beta(u)>L+1e-8
        save(a,f'apangle-{A}-t-{s}-{L}.json.gz')
        ans.append(a)
        L=beta(u)
    print('done',s,len(ans),round(monotonic()-t,3),flush=True)
    save(ans,f'apangle-{A}-set-{s}.json.gz')

if __name__=='__main__':
    A=int(sys.argv[1]);F=1 if A in (0,1,4)else -1
    complete(1)
