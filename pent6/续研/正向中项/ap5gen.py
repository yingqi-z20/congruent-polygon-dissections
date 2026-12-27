from ap5proof import *
import subprocess,json,gzip,random
# h_j = t r^{-j}
@lru_cache(300000)
def neighbors(s,z):
    w,j=z
    for_label=[]
    for h in [-1,1]:
       for k in [j,(j+s)%5,(j-s)%5]:
          t=nb(w,k,h)
          if k==j:for_label.append((t,(t,j,-h)))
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
                for zz in [(w,(j-s)%5),(w,(j+s)%5),(nb(w,j,h),j)]:
                    for u in sites.setdefault(zz,[]):pairs.add((-u,-k))
                    sites[zz].append(k)
            row.append(tri[c])
        rows.append(row)
    return len(tri),rows+sorted(pairs)
def build(s,depth,L,U):
    centers=graph(s,depth,U,L)
    return [(w,j)for w in centers for j in range(5)]
def save_cnf(n,clauses):
    with open('ap5.cnf','w')as f:
        print('p cnf',n,len(clauses),file=f)
        for c in clauses:print(*c,0,file=f)
def cadical(s,Z,L,cap=100000,plain=False):
    n,clauses=formula(s,Z,L)
    if []in clauses:return [Z[clauses.index([])]],[]
    save_cnf(n,clauses)
    p=subprocess.run(['./apcadical','-q','--lrat','--no-binary']+(['--plain']if plain else[])+['-c',str(cap),'ap5.cnf','ap5.lrat'],stdout=subprocess.DEVNULL)
    if p.returncode!=20:return None
    d={}
    with open('ap5.lrat')as f:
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
if __name__=='__main__':
    s,L,U,d,p=sys.argv[1:]
    run(int(s),float(L),float(U),int(d),int(p))
