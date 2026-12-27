"""Exact homogeneous consequences in Q[z]/Phi_42, with no real embedding choices."""
from math import factorial
from functools import cache
from itertools import combinations_with_replacement as mon, product
from flint import fmpq_poly as K


P=K([1,1,0,-1,-1,0,1,0,-1,-1,0,1,1])
Z=K([])
O=K([1])
U=[K([0,1])**i%P for i in range(42)]
assert (U[41]*U[1])%P==O and U[21]==-O

def inv(a):
    h,s,t=a.xgcd(P)
    assert h==O
    return s%P

def scale(a,g):
    return {m:(c*a)%P for m,c in g.items() if c and a}

def plus(*fs):
    r={}
    for f in fs:
        for i,v in f.items():
            r[i]=r.get(i,Z)+v
    return {i:v for i,v in r.items() if v}

def mul(f,g):
    r={}
    for i,v in f.items():
        for j,w in g.items():
            k=tuple(sorted(i+j))
            r[k]=r.get(k,Z)+v*w
    return {i:w for i,c in r.items() if (w:=c%P)}

def con(a):
    return {():a} if a else {}

def dot(a,b):
    return plus(*(mul(x,y)for x,y in zip(a,b)))

def apply(M,b):
    return [dot(r,b) for r in M]

class Board:
    def __init__(self,a,b):
        self.angles=a+b
        self.ori=[0]*len(a)+[1]*len(b)
        self.shifts=[({},{}),({},{})]+[({(2*i,):O},{(2*i+1,):O})for i in range(3)]
        self.s=[]
        self.left={}
        self.right={}
        self.rev={}
        self.order=42
        for j in range(42):
            A,B,C,D=[x.get((),Z) for row in self.term(j,0,0) for x in row]
            det=(A*D-B*C)%P
            if det:
                u=inv(det)
                self.rev[j]=[[con((t*u)%P)for t in row]for row in [[D,-B],[-C,A]]]
            else:
                self.s.append(j)
                self.left[j]=[con(-C),con(A)]
                self.right[j]=[con(-B),con(A)]
                self.rev[j]=[[con(inv(A)),{}],[{},{}]]
    @cache
    def term(self,j,p,q):
        m=[[{},{}],[{},{}]]
        for t,h,(x,y) in zip(self.angles,self.ori,self.shifts):
            for side in range(2):
                v=con(U[(j*t*(-1)**side)%42]/(factorial(p)*factorial(q)))
                for _ in range(p):v=mul(v,(x,y)[side])
                for _ in range(q):v=mul(v,(y,x)[side])
                m[side][side^h]=plus(m[side][side^h],v)
        return m
    def moments(self):
        for j in (0,7,21,35):
            if j in self.s or (len(self.s)==12 and j):continue
            vs=[apply(self.rev[j],[con(O),con(O)])]
            for d in range(1,7):
                k=(j+d)%42
                parts=[apply(self.term(j+l,d-l,0),vs[l])for l in range(d)]
                w=list(map(lambda z:plus(*z),zip(*parts)))
                if k in self.s:
                    yield d,dot(self.left[k],w)
                    break
                vs.append([scale(-O,s)for s in apply(self.rev[k],w)])
    def normalize(self):
        rows={}
        for d,f in self.moments():
            if d!=1:continue
            for j,g in rows.items():
                if (j,) in f:f=plus(f,scale(-f[(j,)],g))
            if not f:continue
            j=min(f)[0];f=scale(inv(f[(j,)]),f)
            for k,g in rows.items():
                if (j,) in g:rows[k]=plus(g,scale(-g[(j,)],f))
            rows[j]=f
        keep=[j for j in range(6) if j not in rows]
        z=[]
        for j in range(6):
            if j in rows:
                z.append({(keep.index(k[0]),):-v for k,v in rows[j].items() if k!=(j,)})
            else:z.append({(keep.index(j),):O})
        self.keep=keep
        self.shifts[2:]=[(z[i],z[i+1]) for i in (0,2,4)]
        self.term.cache_clear()
        assert all(not f for d,f in self.moments() if d==1)
        return z,len(keep)
    def effective(self,j,degree):
        vs=[{j:self.right[j]}]
        for h in range(1,degree+1):
            sums={}
            for d in range(1,h+1):
                for p in range(d+1):
                    q=d-p
                    for k,v in vs[h-d].items():
                        idx=(k+p-q)%42
                        w=apply(self.term(k,p,q),v)
                        sums[idx]=[plus(a,b)for a,b in zip(sums.get(idx,[{},{}]),w)]
            if h==degree:
                return {k:dot(self.left[k],v) for k,v in sums.items() if k in self.s}
            vs.append({k:[scale(-O,s) for s in apply(self.rev[k],v)]for k,v in sums.items()})
    def systems(self):
        modes=self.s
        assert len(modes) in (12,14) and len({j%2 for j in modes})==1
        pairs=[(j,(j+2)%42)for j in modes if (j+2)%42 in modes]
        singles=[(j,)for j in modes if all(j not in p for p in pairs)]
        blocks=pairs+singles
        assert sorted([t for p in blocks for t in p])==modes
        base=[f for d,f in self.moments() if d>1]
        groups=[]
        reps=[]
        for p in blocks:
            rev=tuple(-k%42 for k in reversed(p))
            assert rev in blocks
            if rev<p:continue
            weight=1 if p==rev else 2
            reps.append(p)
            terms=[self.effective(j,2) for j in p]
            cells=[t[k] for t in terms for k in p]
            group=[(0,cells)]
            if len(p)==2:
                u,v,w,t=cells
                det=plus(mul(u,t),scale(-O,mul(v,w)))
                group.append((weight,[det]))
            group.append((len(p)*weight,[]))
            groups.append(group)
        big=len(modes)==14
        assert len(groups)==4
        assert [[n for n,q in g]for g in groups]==[[0,2,4],[0,2,4]]+(
            [[0,2,4],[0,1,2]] if big else [[0,1,2],[0,2]])
        assert sum(g[-1][0]for g in groups)==len(modes)
        for opts in product(*groups):
            if sum(k for k,v in opts)!=len(modes)-8:continue
            eq=base+[g for k,v in opts for g in v]
            sig=''.join(str(k) for k,v in opts)
            if big and sig=='2220':
                a,b=reps[-1]
                more=self.effective(a,4)
                eq+=[more[a],more[b]]
            if not big and sig=='2200':
                # All omitted blocks have rank zero. Restrict B4 to these rows and columns.
                assert reps[-2:]==[(41,1),(5,)]
                sub=(41,1,5,37)
                for j in sub:
                    more=self.effective(j,4)
                    eq.extend(more[k] for k in sub if k in more)
            yield sig,eq
