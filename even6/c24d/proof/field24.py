"""Exact arithmetic in Z[V] and the geometry used in the 24-to-22 certificate."""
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
    """Multiply by V**k. V**12=-1, V**8=V**4-1."""
    k %= 24
    if k >= 12:
        x, k = neg(x), k - 12
    if not k:
        return x
    a = x + (0,) * 4
    b = neg(a[-k:]) + a[:-k]
    return (b[0]-b[8], b[1]-b[9], b[2]-b[10], b[3]-b[11],
            b[4]+b[8], b[5]+b[9], b[6]+b[10], b[7]+b[11])


U = tuple(rot(ONE, j) for j in range(24))


def product(x, y):
    z = [0] * 15
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                z[i+j] += a*b
    for j in range(14, 7, -1):
        z[j-4] += z[j]
        z[j-8] -= z[j]
    return tuple(z[:8])


def bar(x):
    a,b,c,d,e,f,g,h = x
    return (a+e, d, c, b, -e, -d-h, -c-g, -b-f)


def conjugate(x, k):
    y = ZERO
    for j, a in enumerate(x):
        y = add(y, scale(U[j*k % 24], a))
    return y


def inverse(x):
    """Return (v,d) with v*x=d, using all seven non-identity embeddings."""
    v = ONE
    for k in (5, 7, 11, 13, 17, 19, 23):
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
    """Sign of Re(x), by expanding 4*Re(x)=a+b*sqrt(2)+(c+d*sqrt(2))*sqrt(3)."""
    a, b = 4*x[0]+2*x[4], x[1]+2*x[3]-x[5]+x[7]
    c, d = 2*x[2], x[1]+x[5]-x[7]
    s, t = s2(a,b), s2(c,d)
    if s*t >= 0:
        return s or t
    return s * s2(a*a+2*b*b-3*c*c-6*d*d, 2*a*b-6*c*d)


def dot_sign(x, y):
    return sign(product(x, bar(y)))


def cross_sign(x, y):
    return sign(rot(product(bar(x), y), -6))


def norm2(x):
    return product(x, bar(x))


def dot2(x, y):
    p = product(x, bar(y))
    return add(p, bar(p))



N = add(ONE,U[1])
NORMAL = {(m,k):rot(x,k) for m,x in enumerate((ONE,N)) for k in range(12)}
SHIFTS = tuple(range(0,24,4))
T = add(U[5],U[-5])
S2 = add(U[3],U[-3])
A = sub(scale(S2,2),scale(T,3))
B = add(S2,scale(T,3))
C = add(S2,scale(T,5))
L = scale(T,11)
P = rot(inverse(N)[0],1)


def imag_cmp(z,k):
    return sign(sub(rot(z,-6),scale(ONE,k)))


def src(i):
    return i%4+4*(i//24)


def dst(i):
    return i%3


def action(z,i):
    return rot(bar(z) if i>=24 else z,i)


def shift(i):
    return action(U[1],i)


def canonical(z,i):
    w=rot(z,-i)
    return bar(w) if i>=24 else w


def boundary(w):
    assert w in ('X','Y')
    rings=[(A,False),(C,False),(B,True)] if w=='X' else [(L,False),(C,True),(B,False),(A,True)]
    ans=[]
    for r,rev in rings:
        x=product(r,P)
        for j in range(24):
            a,b=rot(x,j-1),rot(x,j)
            ans.append((b,a,(0,j%12)) if rev else (a,b,(0,j%12)))
    return ans


def sector2():
    # Twice the coordinates of the source sector in angles [0,60 degrees].
    for r,rev in ((A,False),(C,False),(B,True)):
        x=scale(product(r,P),2)
        v=[ZERO,r]+[rot(x,j) for j in range(4)]+[rot(r,4),ZERO]
        keys=[(0,6)]+[(0,j)for j in range(5)]+[(0,10)]
        for a,b,s in zip(v,v[1:],keys):
            yield (b,a,s) if rev else (a,b,s)


def check_parameters():
    assert product(P,N)==U[1]
    for i,z in enumerate(U):
        assert bar(z)==U[-i] and product(z,bar(z))==ONE
    assert SHIFTS==tuple(i for i in range(48) if not src(i))
    for i in range(48):
        assert canonical(shift(i),i)==U[1]
    for q,r,s in ((A,637,644),(B,1483,1497),(C,2001,2019),(L,2846,2872)):
        assert sign(sub(scale(q,1000),scale(ONE,2*r)))>0
        assert sign(sub(scale(ONE,s*s),scale(norm2(product(q,P)),10**6)))>0
    assert scale(add(sub(norm2(A),norm2(B)),norm2(C)),11)==scale(norm2(L),3)
    assert all(u%2==0 for z in (sub(A,L),sub(B,C)) for u in z)
    for a,b,k in sector2():
        assert dot2(a,NORMAL[k])==dot2(b,NORMAL[k])
