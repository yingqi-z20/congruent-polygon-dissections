"""Exact certificates for centered rotational triples at prime orders.
Standard library only. Use an interpreter with assertions enabled.
"""
from functools import lru_cache
from itertools import combinations
from collections import Counter
from pathlib import Path
import json,sys,gzip
if not __debug__:raise RuntimeError('Assertions must be enabled.')
digits='0123456789abcdefghijklmnopqrstuvwxyz'
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def scale(a,k):return tuple(x*k for x in a)
def neg(a):return scale(a,-1)
def pc(a,x,y):
    # y^degree times f(x/y)
    z=0;k=1
    for c in reversed(a):
        z=z*x+c*k;k*=y
    return z

class Field:
    def __init__(self,n):
        assert 7<=n<=len(digits) and all(n%j for j in range(2,n))
        self.n=n
        m=self.m=n//2
        O=self.O=(0,)*m
        I=self.I=(1,)+O[1:]
        T=self.T=(0,1)+O[2:]
        p=[(2,)+O,T+(0,)]
        for _ in range(2,m+1):
            p.append(sub((0,)+p[-1][:-1],p[-2]))
        self.F=add(I+(0,),tuple(map(sum,zip(*p[1:]))))
        assert self.F[-1]==1
        self.C=tuple(v[:m] for v in p[:m])
        self.C+=(self.mul(T,self.C[-1]),)
        self.C=self.C[:-1]+(sub(self.C[-1],self.C[-3]),)
        self.C+=self.C[:0:-1]
        ss=[O,I]
        for _ in range(2,n):
            ss.append(sub(self.mul(T,ss[-1]),ss[-2]))
        self.S=tuple(ss)
        assert len(self.C)==len(self.S)==n and self.S[-1]==neg(I)
        # Largest root is isolated in (2-64/n^2,2).
        self.lo=2*n*n-64;self.hi=2*n*n;self.den=n*n
        assert pc(self.F,self.lo,self.den)<0<pc(self.F,self.hi,self.den)
        for _ in range(100):self.refine()
    def refine(self):
        x=self.lo+self.hi
        self.den*=2
        if pc(self.F,x,self.den)>0:self.lo*=2;self.hi=x
        else:self.hi*=2;self.lo=x
    @lru_cache(100000)
    def sgn(self,a):
        if a==self.O:return 0
        while True:
            # Bound the derivative on [0,2].
            err=sum(i*abs(t)*(1<<i)for i,t in enumerate(a))
            z=pc(a,self.lo,self.den)
            if abs(z)>err*(self.hi-self.lo)*self.den**(self.m-2):return 1 if z>0 else -1
            self.refine()
    @lru_cache(300000)
    def mul(self,a,b):
        if a==self.O or b==self.O:return self.O
        m=self.m
        p=[0]*(2*m-1)
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):
                    if y:p[i+j]+=x*y
        for i in range(m-2,-1,-1):
            q=p[i+m]
            if q:
                for j in range(m):p[i+j]-=q*self.F[j]
        return tuple(p[:m])
    @lru_cache(250000)
    def test(self,r,p):
        return self.sgn(add(add(self.mul(r[0],p[0]),self.mul(r[1],p[1])),self.mul(r[2],p[2])))
    @lru_cache(50000)
    def cross(self,a,b):
        def det(i,j):return sub(self.mul(a[i],b[j]),self.mul(a[j],b[i]))
        p=(det(1,2),det(2,0),det(0,1))
        q=self.sgn(p[2])
        return p if q==1 else tuple(map(neg,p)) if q else None
    def initial(self,b):
        # q=X+iY/(2 sin(2pi/n)).  b*pi/n <= arg(q) <= (n-1-b)*pi/n.
        I,O,n=self.I,self.O,self.n
        yield (I,O,scale(I,n)),True
        yield (neg(I),O,scale(I,n)),True
        yield (O,I,O),False
        yield (O,neg(I),scale(I,2*n)),True
        f=sub(scale(I,4),self.mul(self.T,self.T))
        for j,sgn in [(b,1),(n-1-b,-1)]:
            k=((n+1)//2*j)%n
            h=sgn*(-1)**j
            yield (scale(self.mul(f,self.S[k]),-h),scale(self.C[k],h),O),True
    @lru_cache(30000)
    def slot(self,ell,w,j):
        n=self.n
        if isinstance(w,str):
            p=[digits.index(u)for u in w[1:]]
            if w[0]=='-':p.insert(0,0)
            sign=(-1)**len(p)
            coeff=[(h,(-1)**i)for i,h in enumerate(p)]
        else:
            sign=1
            coeff=[(i,x)for i,x in enumerate(w)if x]
        mode=radial=0
        if type(ell)==int:u,d=0,1
        elif len(ell)==3:ell,u,d=ell
        elif len(ell)==4:ell,u,d,mode=ell
        else:ell,u,d,mode,radial=ell
        out=[]
        for k in range(n):
            v=(k+j)%n
            a=sub(self.C[k],self.C[v])
            b=sub(self.S[v],scale(self.S[k],sign))
            for h,x in coeff:b=sub(b,scale(self.S[v-h],2*x))
            c0=self.C[(v+ell)%n]
            offset=scale(sub(self.C[(v+ell+(mode or 1))%n],c0),u)
            t=scale(c0,d)
            b=scale(b,d)
            if mode:b=add(b,sub(offset,scale(c0,radial)))
            else:t=add(t,offset)
            assert self.sgn(c0)
            out.append(((scale(a,d),b,sub(t,scale(self.C[self.m],d))),self.sgn(c0)<0))
        return tuple(out)
    def parse(self,row):
        a,b,c,d=row
        assert all(len(t)==self.m and all(type(k)==int for k in t)for t in [a,b,c])
        assert type(d)==bool
        return (tuple(a),tuple(b),tuple(c)),d
    def region(self,lines):
        V=set()
        for (r,_),(s,_)in combinations(lines,2):
            p=self.cross(r,s)
            if p and all(self.test(u,p)>=0 for u,_ in lines):V.add(p)
        assert V
        strict=[f for f,t in lines if not t]
        assert all(any(self.test(u,p)>0 for p in V)for u in strict)
        def valid(r,t):
            Z=[]
            for p in V:
                h=self.test(r,p)
                if h<0:return False
                if h==0:Z.append(p)
            return t or not Z or any(all(not self.test(u,p)for p in Z)for u in strict)
        def obs(ell,w,j):
            inside=True
            for r,t in self.slot(ell,w,j):
                if valid(r,t):continue
                if valid(tuple(map(neg,r)),not t):return -1
                inside=False
            return int(inside)
        return obs

class Packing:
    def __init__(self,n,a,b):
        self.n=n
        self.angles=(0,a,b)
        self.cover=[]
        for t in (1,-1):
            options=[[]for _ in range(n)]
            for j in range(n):
                p=[j,(j+t*a)%n,(j+t*b)%n]
                for k in p:options[k].append(sum(1<<h for h in p))
            self.cover.append(options)
    @lru_cache(80000)
    def possible(self,f,must,avail):
        if not must:return True
        if must&~avail:return False
        i=(must&-must).bit_length()-1
        return any(not t&~avail and self.possible(f,must&~t,avail^t)for t in self.cover[f][i])
    def graph(self,ell,V,obs):
        assert type(ell)==int and 0<=ell<self.n
        out={}
        for w in sorted(V,key=len,reverse=True):
            assert w[0]in '+-' and all(j in digits[:self.n]for j in w[1:])
            f=(len(w)-1+(w[0]=='-'))%2
            may=must=0
            for j in range(self.n):
                h=obs(ell,w,j)
                if h<0:continue
                nxt=out.get(w+digits[j],3)if h>0 else 3
                if nxt&1:may|=1<<j
                if not nxt&2:must|=1<<j
            j=digits.index(w[-1])if len(w)>1 else 0
            out[w]=int(self.possible(f,must,may&~(1<<j)))+2*int(self.possible(f,must|1<<j,may))
            if not out[w]:return True
        x=out.get('+',3);y=out.get('-',3)
        return not(x&1 and y&2 or y&1 and x&2)

    @lru_cache(50000)
    def options(self,w,j):
        out=[]
        for sign in (1,-1):
            for a in self.angles:
                tr=[]
                for b in self.angles:
                    k=(j+sign*(b-a))%self.n
                    if sign==1:v=w
                    else:
                        t=list(w)+[0];t[j]+=1;t[k]-=1
                        v=tuple(q-t[-1]for q in t[:-1])
                    tr.append((v,k))
                out.append(tuple(tr))
        return out
    def blocked(self,ell,S,obs,limit=None):
        mandatory=set()
        for w,j in S:
            assert type(j)==int and 0<=j<self.n
            assert len(w)==self.n-1 and all(type(t)==int for t in w)
            w=tuple(w)
            if obs(ell,w,j)>0:mandatory.add((w,j))
        if not mandatory:return False
        ids={v:i for i,v in enumerate(mandatory)}
        m=len(ids)
        rows=[[]for _ in mandatory]
        seen=set()
        for v in mandatory:
            for t in self.options(*v):
                if any(obs(ell,w,j)<0 for w,j in t):continue
                tri=[ids.setdefault(q,len(ids))for q in t]
                assert len(set(tri))==3
                mask=sum(1<<i for i in tri)
                if mask not in seen:
                    seen.add(mask)
                    for i in tri:
                        if i<m:rows[i].append(mask)
        def contradiction(left,taken):
            nonlocal limit
            if not left:return False
            if limit is not None:
                limit-=1
                if limit<0:return False
            opts=None;u=left
            while u:
                b=u&-u;u-=b
                q=[v for v in rows[b.bit_length()-1]if not v&taken]
                if not q:return True
                if opts is None or len(q)<len(opts):opts=q
                if len(opts)==1:break
            return all(contradiction(left&~a,taken|a)for a in opts)
        return contradiction((1<<m)-1,0)

def verify(n,table):
    K=Field(n)
    jobs={(a,b):tree for a,b,tree in table}
    H=Counter()
    for b in range(2,n//2+1):
        for a in range(1,b):
            P=Packing(n,a,b)
            L=list(K.initial(b))
            stream=iter(jobs[a,b])
            def walk(depth):
                z=next(stream)
                if len(z)==2:
                    ell,V=z
                    assert P.graph(ell,V,K.region(L))
                    H['depth']=max(H['depth'],depth)
                    H['stars']=max(H['stars'],len(V))
                    H['leaves']+=1
                    return
                if len(z)==3:
                    anchor,mark,S=z
                    ell,u,d,*mode=anchor
                    assert mark=='sites' and all(type(t)==int for t in anchor)
                    assert 0<=ell<n and u>=0 and d>0 and (mode in ([],[1],[-1]) or (len(mode)==2 and mode[0]in (-1,1)))
                    assert P.blocked(tuple(anchor),S,K.region(L))
                    H['depth']=max(H['depth'],depth)
                    H['sites']=max(H['sites'],len(S))
                    H['leaves']+=1
                    return
                r,t=K.parse(z)
                for item in [(r,t),(tuple(map(neg,r)),not t)]:
                   L.append(item);walk(depth+1);L.pop()
            walk(0)
            assert next(stream,None)is None
            H['cases']+=1
    print('Prime',n,'verified',dict(H),flush=True)

if __name__=='__main__':
    for key in sys.argv[1:] or ['11','13','19']:
        n=int(key)
        path=Path(__file__).with_name(f'orb-prime-{n}.json.gz')
        verify(n,json.loads(gzip.decompress(path.read_bytes())))
