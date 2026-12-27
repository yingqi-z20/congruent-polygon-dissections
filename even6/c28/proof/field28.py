"""Exact arithmetic in Z[V] and the geometry used in the 28-to-22 certificate."""
from math import gcd, lcm
from functools import lru_cache

ZERO = (0,) * 12
ONE = (1,) + (0,) * 11


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def scale(x, k):
    return tuple(k * a for a in x)


def neg(x):
    return tuple(-a for a in x)


def rot(x,k):
    """Multiply by V**k. V**14=-1, V**12=V**10-V**8+V**6-V**4+V**2-1."""
    k %= 28
    if k>=14:
        x,k=neg(x),k-14
    if not k:
        return x
    a=x+(0,0)
    b=neg(a[-k:])+a[:-k]
    u,v=b[12:]
    return (b[0]-u,b[1]-v,b[2]+u,b[3]+v,b[4]-u,b[5]-v,
            b[6]+u,b[7]+v,b[8]-u,b[9]-v,b[10]+u,b[11]+v)


U=tuple(rot(ONE,j) for j in range(28))


def product(x,y):
    z=[0]*23
    for i,a in enumerate(x):
        if a:
            for j,b in enumerate(y):
                z[i+j]+=a*b
    for j in range(22,11,-1):
        a=z[j]
        z[j-2]+=a
        z[j-4]-=a
        z[j-6]+=a
        z[j-8]-=a
        z[j-10]+=a
        z[j-12]-=a
    return tuple(z[:12])


def bar(x):
    a,b,c,d,e,f,g,h,i,j,k,l=x
    return (a+c,b,-c,-b-l,c-k,b-j,-c-i,-b-h,c-g,b-f,-c-e,-b-d)


def conjugate(x, k):
    y = ZERO
    for j, a in enumerate(x):
        y = add(y, scale(U[j*k % 28], a))
    return y


def inverse(x):
    """Return (v,d) with v*x=d, using all eleven non-identity embeddings."""
    v = ONE
    for k in (3, 5, 9, 11, 13, 15, 17, 19, 23, 25, 27):
        v = product(v, conjugate(x, k))
    q = product(x, v)
    assert q[1:] == ZERO[1:] and q[0] > 0
    g = gcd(q[0], *v)
    return tuple(t//g for t in v), q[0]//g


@lru_cache(None)
def bounds(bits):
    """Dyadic interval arithmetic for h_j=2*cos(j*pi/14), j=0,...,11."""
    D=1<<bits
    def F(t):
        return t**6-7*D**2*t**4+14*D**4*t*t-7*D**6
    a,b=D*19//10,2*D
    assert F(a)<0<F(b)
    while b-a>1:
        c=(a+b)//2
        if F(c)>0:
            b=c
        else:
            a=c
    lo,hi=[2*D,a],[2*D,b]
    for j in range(2,12):
        p,q=lo[-1],hi[-1]
        lo.append(min(p*a,p*b)//D-hi[-2])
        hi.append(-((-max(q*a,q*b))//D)-lo[-3])
    return lo,max(u-v for u,v in zip(hi,lo))


def sign(x):
    """Exact sign of the real part. Distinguish zero by conjugation."""
    bits=128
    while True:
        t,eps=bounds(bits)
        a=sum(u*v for u,v in zip(t,x))
        b=sum(map(abs,x))*eps
        if abs(a)>b:
            return 1 if a>0 else -1
        if bar(x)==neg(x):
            return 0
        bits*=2


def dot_sign(x, y):
    return sign(product(x, bar(y)))


def cross_sign(x, y):
    return sign(rot(product(bar(x), y), -7))


def norm2(x):
    return product(x, bar(x))


def dot2(x, y):
    p = product(x, bar(y))
    return add(p, bar(p))



N = add(ONE,U[1])
NORMAL = {(m,k):rot(x,k) for m,x in enumerate((ONE,N)) for k in range(14)}
SHIFTS = (0,7,14,21,31,38,45,52)
G,H,J = (add(U[k],U[-k]) for k in (1,2,6))
A = sub(scale(H,2),scale(J,6))
B = sub(scale(H,2),scale(J,2))
C = scale(G,2)
L = scale(J,11)
P = rot(inverse(N)[0],1)


def src(i):
    return (i-3*(i//28))%7


def dst(i):
    return (i-2*(i//28))%4


def action(z,i):
    return rot(bar(z) if i>=28 else z,i)


def shift(i):
    return U[i%28]


def canonical(z,i):
    w=rot(z,-i)
    return bar(w) if i>=28 else w


def boundary(w):
    assert w in ('X','Y')
    rings=[(A,False),(C,False),(B,True)] if w=='X' else [(L,False),(C,True),(B,False),(A,True)]
    ans=[]
    for r,rev in rings:
        x=product(r,P)
        for j in range(28):
            a,b=rot(x,j-1),rot(x,j)
            ans.append((b,a,(0,j%14)) if rev else (a,b,(0,j%14)))
    return ans


def sector2():
    # Twice the coordinates of the source sector in angles from 3*pi/28 to 10*pi/28.
    for r,rev in ((A,False),(C,False),(B,True)):
        x=scale(product(r,P),2)
        v=[ZERO]+[rot(x,j) for j in (1,2,3,4)]+[rot(r,5),ZERO]
        keys=[(1,8),(0,2),(0,3),(0,4),(0,5),(0,12)]
        for a,b,s in zip(v,v[1:],keys):
            yield (b,a,s) if rev else (a,b,s)


def check_parameters():
    assert product(P,N)==U[1]
    for i,z in enumerate(U):
        assert bar(z)==U[-i] and product(z,bar(z))==ONE
    assert SHIFTS==tuple(i for i in range(56) if not src(i))
    for i in range(56):
        assert canonical(shift(i),i)==ONE
    for q,r,s in ((A,466,467),(B,1356,1357),(C,1949,1950),(L,2447,2448)):
        assert sign(sub(scale(q,1000),scale(ONE,2*r)))>0
        assert sign(sub(scale(ONE,2*s),scale(q,1000)))>0
    assert scale(add(sub(norm2(A),norm2(B)),norm2(C)),11)==scale(norm2(L),4)
    assert all(u%2==0 for z in (sub(A,B),C) for u in z)
    for a,b,k in sector2():
        assert dot2(a,NORMAL[k])==dot2(b,NORMAL[k])
