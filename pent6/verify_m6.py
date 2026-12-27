"""Exact verification of a continuous four-parameter exclusion certificate.
No dependencies beyond Python 3.10. Run with assertions enabled.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd
from pathlib import Path
import gzip
import json

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# In Z[phi] we have phi^2=1+phi and phi=(1+sqrt(5))/2.
O=(0,0)
I=(1,0)
F=(0,1)
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def neg(x):return (-x[0],-x[1])
def mul(x,y):
    a,b=x;c,d=y
    return a*c+b*d,a*d+b*c+b*d
def sgn(x):
    a,b=x
    k=2*a+b
    if b==0:return (k>0)-(k<0)
    if k*k<5*b*b:return 1 if b>0 else -1
    return 1 if k>0 else -1

def dot(x,y):
    u=v=0
    for (a,b),(c,d)in zip(x,y):
        u+=a*c+b*d
        v+=a*d+b*c+b*d
    return u,v

def cross(x,y,Lx,Ly):
    # Homogeneous coordinates of the intersection of xy with L=0.
    z=[add(mul(Lx,b),neg(mul(Ly,a)))for a,b in zip(x,y)]
    u,v=z[-1]
    z=[mul(t,(u+v,-v))for t in z]
    g=gcd(*(t for p in z for t in p))
    assert z[-1][0] and z[-1][1]==0
    if z[-1][0]<0:g=-g
    return tuple((a//g,b//g)for a,b in z)

@lru_cache(maxsize=130000)
def test(row,x):return sgn(dot(row,x))
def opposite(row):return tuple(map(neg,row))

class Region:
    def __init__(self,points,strict,bit):
        self.points=points
        self.strict=strict
        self.bit=bit
        self.table={}
        assert self.points
        # Every strict inequality must be strict at a point.
        v=strict
        for mask in points.values():v&=mask
        assert not v
    @staticmethod
    def box():
        pts={}
        for bits in product((0,1),repeat=4):
            x=tuple((k*(1-2*t),0)for k,t in zip((2,4,2,4),bits))+(I,)
            pts[x]=sum(1<<(2*i+t)for i,t in enumerate(bits))
        return Region(pts,0,1<<8)
    def split(self,row,closed,want_right=True):
        P={};M={};Z={};B=self.bit
        for x,k in self.points.items():
            sign=test(row,x)
            if sign>0:P[x]=k
            elif sign<0:M[x]=k
            else:Z[x]=k|B
        for x,k in P.items():
            for y,j in M.items():
                # The smallest face containing x and y is the intersection
                # of their common tight constraints. It is an edge precisely
                # when no third vertex belongs to that face.
                f=k&j
                if f.bit_count()>=3 and sum(t&f==f for t in self.points.values())==2:
                    z=cross(x,y,dot(row,x),dot(row,y))
                    Z[z]=(k&j)|B
        left=Region(P|Z,self.strict|(0 if closed else B),B*2)
        if not want_right:return left
        right=Region(M|Z,self.strict|(B if closed else 0),B*2)
        return left,right
    def ok(self,row,closed):
        t=(row,closed)
        if t in self.table:return self.table[t]
        all_tight=self.strict
        zero=False
        for x,k in self.points.items():
            s=test(row,x)
            if s<0:
                self.table[t]=False
                return False
            if not s:
                all_tight&=k
                zero=True
        ok=closed or not zero or bool(all_tight)
        self.table[t]=ok
        return ok

# Projection arrays indexed by the five directions r^i.
# co[i]=2 Re(r^i), sn[i]=Im(r^i)/sin(72 degrees).
co=((2,0),(-1,1),(0,-1),(0,-1),(-1,1))
sn=(O,I,(-1,1),(1,-1),(-1,0))
def five(a,b):
    x=[a,b]
    for _ in range(3):x.append(add(mul((-1,1),x[-1]),neg(x[-2])))
    return tuple(x)
def read_node(code):
    assert len(code)==17 and all(type(x)==int for x in code)
    j=code[0]
    assert 0<=j<10
    arrays=[five(tuple(code[t:t+2]),tuple(code[t+2:t+4])) for t in (1,5,9,13)]
    return j,*arrays

def rotate(z,b,m):
    j,*rest=z
    w=((j+b)%5)+5*((j>=5)^m)
    return w,*(tuple(neg(v[(i+b)%5]) if m else v[(i+b)%5]for i in range(5))for v in rest)

def shift(z,idx,bar,inv):
    if idx==0:return z
    j,*v=z
    i=(idx-1)*2
    for k,d in enumerate((co,sn)):
        if inv^(k==1 and not bar):d=tuple(map(neg,d))
        v[i+k]=tuple(map(add,v[i+k],d))
    return j,*v

@lru_cache(maxsize=5000)
def triples(z,angles):
    out=[]
    for k in range(3):
        for bar in (False,True):
            a=tuple((-t if bar else t)for t in (0,*angles))
            x=shift(rotate(z,-a[k],k==2),k,bar,True)
            def move(i):
                return rotate(shift(x,i,bar,False),a[i],i==2)
            assert move(k)==z
            out.append((move((k+1)%3),move((k+2)%3)))
    return tuple(out)

@lru_cache(maxsize=15000)
def faces(z,base):
    j,*rest=z
    p,q=base
    assert (p>0 and q>=0) or (p==-1 and q in (-1,1))
    A,B=((p%100,0),(q,0)) if p>0 else (F,I)
    den=add(A,B) if p<100 else (p//100,0)
    assert sgn(den)>0
    out=[]
    for k in range(5):
        u=(j+k)%5
        e,f=co[u],co[(u+1)%5]
        if j>=5:e,f=neg(e),neg(f)
        start=add(mul(A,e),mul(B,f))
        row=tuple(mul(den,V[k])for V in rest)+(add(mul(F,den),start),)
        drift=0 if p>0 else q*sgn(add(f,neg(e)))
        if not drift:drift=-sgn(start)
        assert drift
        out.append((row,drift>0))
    return tuple(out)

def verify_leaf(angles,C,base,sites):
    # A contradiction can be proved without deciding uncertain containment.
    # Omit a mandatory site unless it always lies inside the pentagon.
    # Keep a candidate unless a whole partner site is provably outside.
    assert sites
    unknown=set()
    for z in sites:
        if all(C.ok(g,d)for g,d in faces(z,base)):unknown.add(z)
    assert unknown
    eq={}
    def key(z):
        if z not in eq:
            j,*r=z
            eq[z]=(j,tuple(dot(v,x)for x in C.points for v in list(zip(*r))[:2]))
        return eq[z]
    def blocked(z):
        return any(C.ok(opposite(g),not d)for g,d in faces(z,base))
    def enumerate_graph(use_equations):
        sites={}
        def ix(z):
            t=key(z) if use_equations else z
            if t not in sites:sites[t]=len(sites)
            return sites[t]
        for z in unknown:ix(z)
        need=len(sites)
        triples_set=set()
        for z in unknown:
            i=ix(z)
            choices=0
            for v,w in triples(z,angles):
                if blocked(v) or blocked(w):continue
                t=tuple(sorted((i,ix(v),ix(w))))
                assert len(set(t))==3
                triples_set.add(t)
                choices+=1
            if not choices:return True
        # Seek a disjoint family covering all required sites. Each option is
        # a bit mask of all three sites including any optional sites.
        rows=[[]for _ in range(need)]
        for t in triples_set:
            m=sum(1<<i for i in t)
            for i in t:
                if i<need:rows[i].append(m)
        def impossible(left,taken):
            if not left:return False
            smallest=None
            u=left
            while u:
                p=u&-u
                v=[m for m in rows[p.bit_length()-1]if not m&taken]
                if not v:return True
                if smallest is None or len(v)<len(smallest):smallest=v
                if len(v)==1:break
                u-=p
            for m in smallest:
                if not impossible(left&~m,taken|m):return False
            return True
        return impossible((1<<need)-1,0)
    assert enumerate_graph(False) or enumerate_graph(True)
    return len(unknown)

def sector(j,on_ray):
    def row(i):return co[i%5],neg(sn[i%5]),O,O,O
    R=Region.box().split(row(j),on_ray,False)
    if on_ray:R=R.split(opposite(row(j)),True,False)
    return R.split(row(j+2),False,False)

def verify(angles,j,on_ray,data):
    table,tree=data
    parsed=[]
    for record in table:
        p,q,*rows=record
        assert type(p)==type(q)==int
        parsed.append(((p,q),tuple(read_node(row)for row in rows)))
    counts=Counter()
    it=iter(tree)
    def walk(C,depth):
        row=next(it)
        if isinstance(row,list):
            assert len(row)==11 and row[10] in (0,1)
            assert all(type(x)==int for x in row)
            normal=tuple((row[h],row[h+1])for h in (0,2,4,6,8))
            l,r=C.split(normal,bool(row[-1]))
            walk(l,depth+1)
            walk(r,depth+1)
        else:
            assert type(row)==int and 1<=row<=len(parsed)
            n=verify_leaf(angles,C,*parsed[row-1])
            counts['max_sites']=max(counts['max_sites'],n)
            counts['leaves']+=1
            counts['depth']=max(counts['depth'],depth)
    walk(sector(j,on_ray),0)
    assert next(it,None) is None
    assert counts['leaves']*2==len(tree)+1
    print('angles',angles,'j',j,'ray' if on_ray else 'cone',dict(counts),flush=True)
    return counts

def check(k,j,s):
    src=Path(__file__).with_name(f'mixed-{k}-{j}-{s}.json.gz')
    data=json.loads(gzip.decompress(src.read_bytes()))
    return verify(tuple(map(int,k)),j,not s,data)
if __name__=='__main__':
    import sys
    jobs=[(v[:2],int(v[2]),int(v[3]))for v in sys.argv[1:]]
    if not jobs:jobs=[('02',j,s)for j in range(5)for s in range(2)]
    total=sum(check(k,j,s)['leaves']for k,j,s in jobs)
    print("Verified",total,"leaves.")
