"""Exact arithmetic in Z[V] and the geometry used in the 16-to-20 certificate."""
from math import gcd, lcm
from functools import lru_cache

ZERO = (0,) * 8
ONE = (1,) + (0,) * 7


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def scale(x, k):
    return tuple(k * a for a in x)


def neg(x):
    return tuple(-a for a in x)


def rot(x, k):
    """Multiply by V**k, V**8=-1."""
    k %= 16
    if k >= 8:
        x,k=neg(x),k-8
    return neg(x[-k:])+x[:-k] if k else x


U = tuple(rot(ONE,j) for j in range(16))


def product(x, y):
    z = [0] * 15
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                z[i+j] += a*b
    for j in range(14, 7, -1):
        z[j-8] -= z[j]
    return tuple(z[:8])


def bar(x):
    a,b,c,d,e,f,g,h = x
    return (a,-h,-g,-f,-e,-d,-c,-b)


def conjugate(x, k):
    y = ZERO
    for j, a in enumerate(x):
        y = add(y, scale(U[j*k % 16], a))
    return y


def inverse(x):
    """Return (v,d) with v*x=d, using all seven non-identity embeddings."""
    v = ONE
    for k in (3, 5, 7, 9, 11, 13, 15):
        v = product(v, conjugate(x, k))
    q = product(x, v)
    assert q[1:] == ZERO[1:] and q[0] > 0
    g = gcd(q[0], *v)
    return tuple(t//g for t in v), q[0]//g


def sgn(t):
    return (t > 0) - (t < 0)


def s2(a, b):
    """Sign of a+b*sqrt(2)."""
    if a*b >= 0:
        return sgn(a+b)
    return sgn(a) * sgn(a*a-2*b*b)


def sign(x):
    """2*Re(x) = a+b*sqrt(2)+(c+d*sqrt(2))*sqrt(2+sqrt(2))."""
    a,b=2*x[0],x[2]-x[6]
    c,d=x[1]-x[7]-x[3]+x[5],x[3]-x[5]
    s,t=s2(a,b),s2(c,d)
    if s*t>=0:
        return s or t
    return s*s2(a*a+2*b*b-2*c*c-4*d*d-4*c*d,
                2*a*b-c*c-2*d*d-4*c*d)


def dot_sign(x, y):
    return sign(product(x, bar(y)))


def cross_sign(x, y):
    return sign(rot(product(bar(x), y), -4))


def norm2(x):
    return product(x, bar(x))


def dot2(x, y):
    p = product(x, bar(y))
    return add(p, bar(p))



N = add(ONE,U[1])
NORMAL = {(m,k):rot(x,k) for m,x in enumerate((ONE,N)) for k in range(8)}
SHIFTS = (0,8,19,27)
G,H,J = (add(U[k],U[-k]) for k in (1,2,3))
F = sub(scale(ONE,2),G)
A = sub(scale(add(G,J),2),scale(ONE,4))
B = sub(scale(G,4),scale(H,2))
C = add(scale(ONE,4),H)
L = scale(H,5)


def exact_quotient(x,y):
    u,d=inverse(y)
    p=product(u,x)
    assert all(a%d==0 for a in p)
    return tuple(a//d for a in p)


def apex(q):
    return rot(exact_quotient(q,N),1)


def src(i):
    return (i-3*(i//16))%8


def dst(i):
    return i//16


def action(z,i):
    return rot(bar(z) if i>=16 else z,i)


def shift(i):
    return U[i%16]


def canonical(z,i):
    w=rot(z,-i)
    return bar(w) if i>=16 else w


def boundary(w):
    assert w in ('X','Y')
    rings=[(A,False),(C,False),(B,True)] if w=='X' else [(L,False),(C,True),(B,False),(A,True)]
    ans=[]
    for r,rev in rings:
        x=apex(r)
        for j in range(16):
            a,b=rot(x,j-1),rot(x,j)
            ans.append((b,a,(0,j%8)) if rev else (a,b,(0,j%8)))
    return ans


def sector():
    # Angles from 33.75 degrees through 123.75 degrees.
    for r,rev in ((A,False),(C,False),(B,True)):
        x=apex(r)
        v=[ZERO]+[rot(x,j) for j in range(1,6)]+[ZERO]
        keys=[(1,5),(0,2),(0,3),(0,4),(0,5),(1,1)]
        for a,b,s in zip(v,v[1:],keys):
            yield (b,a,s) if rev else (a,b,s)


def check_parameters():
    for i,z in enumerate(U):
        assert bar(z)==U[-i] and product(z,bar(z))==ONE
    assert SHIFTS==tuple(i for i in range(32) if not src(i))
    for i in range(32):
        assert canonical(shift(i),i)==ONE
    for q,r in ((A,613),(B,2281),(C,2707),(L,3535)):
        assert sign(sub(scale(q,1000),scale(ONE,2*r)))>0
        assert sign(sub(scale(ONE,2*r+2),scale(q,1000)))>0
    assert scale(add(sub(norm2(A),norm2(B)),norm2(C)),5)==norm2(L)
    a,b,c,d=(exact_quotient(q,product(F,N)) for q in (A,B,C,L))
    assert all(u%2==0 for u in sub(add(a,c),add(b,d)))
    for a,b,k in sector():
        assert dot2(a,NORMAL[k])==dot2(b,NORMAL[k])
