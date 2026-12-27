"""Arithmetic in Z[φ]. Real coordinates in D2 proof use u=x+i y/(2 sin 72°)."""
from functools import lru_cache
from itertools import combinations, product
from math import gcd
zero=(0,0)
one=(1,0)
phi=(0,1)
root5=(-1,2)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def neg(a):return -a[0],-a[1]
def mul(a,b):
    x,y=a;z,w=b
    return x*z+y*w,x*w+y*z+y*w
def scale(a,k):return a[0]*k,a[1]*k
def conj(a):return a[0]+a[1],-a[1]
def sign(a):
    x,y=a
    x=2*x+y
    if x==y==0:return 0
    if x*y<0 and x*x>5*y*y:return 1 if x>0 else -1
    return 1 if y>0 or (y==0 and x>0)else -1
def ap(a):return a[0]+1.618033988749895*a[1]
def dot(A,B):
    x=y=0
    for (a,b),(c,d)in zip(A,B):
        x+=a*c+b*d;y+=a*d+b*c+b*d
    return x,y
def det(a,b,c):
    return add(sub(mul(a[0],sub(mul(b[1],c[2]),mul(b[2],c[1]))),mul(a[1],sub(mul(b[0],c[2]),mul(b[2],c[0])))),mul(a[2],sub(mul(b[0],c[1]),mul(b[1],c[0]))))
def normalized(a):
    h=conj(a[-1])
    b=[mul(z,h)for z in a]
    g=gcd(*(k for z in b for k in z))
    assert g and b[-1][0]
    if b[-1][0]<0:g=-g
    return tuple((x//g,y//g)for x,y in b)
def vertex(A,B,C):
    D=det(A,B,C)
    if D==zero:return None
    return normalized(tuple(neg(det(A[:i]+A[3:]+A[i+1:3],B[:i]+B[3:]+B[i+1:3],C[:i]+C[3:]+C[i+1:3]))for i in range(3))+(D,))
def point(c):return tuple(ap(x)/c[-1][0] for x in c[:-1])
def normedge(row):
    g=gcd(*(k for z in row for k in z))
    if g==0:return row
    return tuple((x//g,y//g)for x,y in row)
def bits(n):
    while n:
        m=n&-n;yield m.bit_length()-1;n-=m
class Pool:
    def __init__(self):
        self.tab={};self.edges=[];self.measure={};self.vi={}
    def register(self,row):
        j=self.tab.get(row)
        if j is not None:return j
        j=len(self.edges)
        self.edges.append(row);self.tab[row]=j
        return j
    def val(self,j,v):
        k=(j,v)
        r=self.measure.get(k)
        if r is None:
            r=self.measure[k]=sign(dot(self.edges[j],v))
        return r
    def vertex(self,i,j,k):
        key=tuple(sorted((i,j,k)))
        if key not in self.vi:self.vi[key]=vertex(self.edges[i],self.edges[j],self.edges[k])
        return self.vi[key]
P=Pool()
class Cell:
    def __init__(self,vs,strict=0):
        self.vs=vs
        self.strict=strict;self.cache={}
        self.crt=None
    @staticmethod
    def box(limits):
        H=[]
        for i,k in enumerate(limits):
            for sg in [1,-1]:
                row=tuple(scale(one,sg if i==j else 0) for j in range(3))+(scale(one,k),)
                H.append(P.register(row))
        vs={}
        for t in product([0,1],repeat=3):
            a,b,c=[H[2*j+u]for j,u in enumerate(t)]
            vs[P.vertex(a,b,c)]=(1<<a)|(1<<b)|(1<<c)
        return Cell(vs)
    def center(self):
        if self.crt is not None:return self.crt
        # Positive combination of homogeneous representatives.
        c=tuple((sum(x[0] for x in v),sum(x[1]for x in v))for v in zip(*self.vs))
        self.crt=c
        return c
    def classify(self,j,allow):
        key=(j,allow)
        if key in self.cache:return self.cache[key]
        pos=negc=zero_n=0;mask=self.strict
        for v,m in self.vs.items():
            z=P.val(j,v)
            if z>0:pos+=1
            elif z<0:negc+=1
            else:zero_n+=1;mask&=m
            if pos and negc:break
        if zero_n and not mask:
            if allow:pos+=1
            else:negc+=1
        if pos and negc:r=0
        elif pos:r=1
        elif negc:r=-1
        else:raise AssertionError
        self.cache[key]=r
        return r
    def split(self,j,allow):
        # Positive child keeps L>=0 when allow, L>0 otherwise.
        f=self.classify(j,allow)
        if f:return (self,None) if f==1 else (None,self)
        pos={};negv={};z={};mask=1<<j
        for v,m in self.vs.items():
            a=P.val(j,v)
            if a>0:pos[v]=m
            elif a<0:negv[v]=m
            else:z[v]=m|mask
        for p in pos.values():
            for n in negv.values():
                common=p&n
                if common.bit_count()<2:continue
                for a,b in combinations(bits(common),2):
                    v=P.vertex(a,b,j)
                    if v is not None:
                        z[v]=z.get(v,0)|common|mask
                        break
        assert z
        left=Cell(pos|z,self.strict if allow else self.strict|mask)
        right=Cell(negv|z,self.strict|mask if allow else self.strict)
        assert left.classify(j,allow)==1 and right.classify(j,allow)==-1
        return left,right
    def cut(self,row,allow=True):
        a=P.register(row)
        return self.split(a,allow)[0]
