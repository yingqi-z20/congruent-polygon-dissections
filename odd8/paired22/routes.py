"""Only a route certificate for the candidate 22-gon graph. No weight certificate."""
from functools import lru_cache
from fractions import Fraction
from pathlib import Path
from itertools import permutations
import math
if not __debug__:
    raise RuntimeError("Assertions are required")
def f(u):
    return u**5-u**4-4*u**3+3*u**2+3*u-1
L,H=Fraction(19,10),Fraction(2)
for _ in range(100):
    w=(L+H)/2
    if f(w)<0:L=w
    else:H=w
assert f(L)<0<f(H)
D=H.denominator*L.denominator
LL=tuple(int((L**i)*D**4) for i in range(5))
HH=tuple(int((H**i)*D**4) for i in range(5))
@lru_cache(None)
def sign(p):
    if not any(p):return 0
    l=h=0
    for x,a,b in zip(p,LL,HH):
        l+=x*(a if x>0 else b)
        h+=x*(b if x>0 else a)
    assert l>0 or h<0,(p,l,h)
    return 1 if l>0 else -1
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def mul(c,x):return tuple(c*v for v in x)
def prod(x,y):
    p=[0]*9
    for i,a in enumerate(x):
        for j,b in enumerate(y):p[i+j]+=a*b
    for k in range(8,4,-1):
        for i,b in enumerate((1,-3,-3,4,1)):p[k-5+i]+=p[k]*b
    return tuple(p[:5])
Z=(0,)*5
E=(1,0,0,0,0)
U=(0,1,0,0,0)
O=Z+Z
def rot(x):return mul(-1,x[5:])+add(x[:5],prod(U,x[5:]))
def rays(x):
    p=[]
    for _ in range(22):p.append(x);x=rot(x)
    assert x==p[0]
    return p
W=rays(E+Z)
@lru_cache(None)
def proj(x):
    return tuple(add(h[:5],h[5:])for h in rays(x))
def norm(x):
    p,q=x[:5],x[5:]
    return add(add(prod(p,p),prod(q,q)),prod(U,prod(p,q)))
tau=proj(W[0])[5]
a=(1,6,-3,-2,1)
R=mul(13,tau);b=add(a,tau);c=sub(R,b);d=sub(R,a)
for t,j,k in [(a,893,895),(tau,284,285),(R,3700,3701)]:
    assert sign(sub(mul(1000,t),mul(j,E)))==1
    assert sign(sub(mul(k,E),mul(1000,t)))==1
assert sign(sub(mul(10000,add(U,mul(2,E))),mul(4*98**2,E)))>0
S=2**16
def corner(h):return mul(S,h)+Z
def tip(h):return mul(S//2,h)*2
def legal(points,layer,core):
    Q=[proj(p)for p in points]
    # |dx| < .06, cos(pi/22) > .98, so all projection changes are below .062.
    margin=mul(62*S if core else 0,E)
    def upper(h):
        y=sub(mul(1000*S,h),margin)
        return all(sign(sub(y,mul(1000,v)))>=0 for z in Q for v in z)
    def lower(h):
        y=add(mul(1000*S,h),margin)
        return any(all(sign(sub(mul(1000,v),y))>=0 for v in z)for z in zip(*Q))
    if layer<11:return (upper(b) and lower(a))or(upper(d)and lower(c))
    return upper(a)or(upper(c)and lower(b))or(upper(R)and lower(d))
def walk(P,layer,ids,k,core=False):
    offset=O
    for i in ids:
        assert 0<=i<44
        s=(i-(i//22)*k)%11;t=11+i//22
        assert layer in (s,t)
        offset=add(offset,mul(S if layer==s else -S,W[i%22]))
        layer=s+t-layer
        assert legal([add(p,offset)for p in P],layer,core)
    return layer,offset
def determinant(x):
    cols=[prod(x,tuple(int(a==b)for a in range(5)))for b in range(5)]
    return sum((-1)**sum(v>w for j,v in enumerate(I)for w in I[j+1:])
               *math.prod(row[v]for row,v in zip(cols,I))for I in permutations(range(5)))
def short(k,switch,step):
    for tag,ids in enumerate((switch,step)):
        layer,x=walk([O],11,ids,k,True)
        assert layer==12-tag and all(z%S==0 for z in x)
        h=norm(tuple(z//S for z in x))
        assert sign(sub(mul((16-8*tag)**2,E),mul(10**6,h)))>0
        if tag:assert determinant(h)==1
def mid(x,y):
    z=add(x,y);assert all(v%2==0 for v in z)
    return tuple(v//2 for v in z)
def offsets(P,layer,k):
    for j in (layer,layer+11,layer+k,layer+k+11):
        v=mul(S,W[j%22])
        yield [norm(add(x,v))for x in P]
def verify(k):
    lines=iter(Path(__file__).with_name('k%d.txt'%k).read_text().splitlines())
    leaves=0
    def rec(P,i):
        nonlocal leaves
        n,*ids=map(int,next(lines).split())
        if n==-1:
            assert not ids
            x,y,z=P;r,s,t=mid(x,y),mid(y,z),mid(x,z)
            for Q in ((x,r,t),(r,y,s),(t,s,z),(r,s,t)):rec(Q,i)
            return
        leaves+=1
        assert len(ids)==n
        if not ids:
            assert any(all(sign(sub(mul(S*S,E),mul(625,h)))>=0 for h in H)for H in offsets(P,i,k))
            return
        j,v=walk(P,i,ids,k)
        assert j<11
        prev=list(offsets(P,i,k))
        assert any(all(sign(sub(mul(10000,sub(t,z)),mul(S*S,E)))>0 for old in prev for t,z in zip(old,H))
                   for H in offsets([add(x,v)for x in P],j,k))
    for u,v in ((a,b),(c,d)):
        for Q in ((corner(u),corner(v),tip(v)),(corner(u),tip(v),tip(u))):
            for i in range(11):rec(Q,i)
    assert next(lines,None)is None
    print('path certificate k=%d leaves=%d'%(k,leaves))
if __name__=='__main__':
    short(5,(0,11,10,37,34,18,3,14,16,5,12,28,39,1,7,34),
            (0,11,4,31,36,20,13,29,22,17,4,31,35,19,12,28,33,17))
    short(4,(0,11,18,33,31,42,35,9,10,25,31,16,4,41,40,29),
            (0,11,4,41,30,4,13,28,27,12,3,29,40,3,10,21))
    for k in (4,5):verify(k)
