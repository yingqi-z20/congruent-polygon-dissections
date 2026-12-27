from ap5gen import *
from glob import glob
def existing(s):
    out=[]
    for fn in glob(f'ap5-t-{s}-*.json.gz'):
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
        for D in range(dep,dep+4):
            a=proof(s,D,L,L,cap=30000,plain=True)
            if a:break
        if not a:
            print('STOP',s,L,flush=True)
            break
        B,U,Z,pr=a
        _,u=narrow(s,Z,beta(B))
        a=(B,u,Z,pr)
        assert beta(B)<L+1e-8 and beta(u)>L+1e-8
        save(a,f'ap5-t-{s}-{L}.json.gz')
        ans.append(a)
        L=beta(u)
    print('done',s,len(ans),round(monotonic()-t,3),flush=True)
    save(ans,f'ap5-set-{s}.json.gz')
if __name__=='__main__':complete(int(sys.argv[1]),*map(float,sys.argv[2:]))
