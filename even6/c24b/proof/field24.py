"""Exact arithmetic in Z[V] and the geometry used in the 24-to-18 certificate."""
from math import gcd, lcm
from functools import lru_cache

ZERO = (0,) * 8
ONE = (1,) + (0,) * 7
B = (1, 0, 0, 0, -1, 1, 0, 0)
A = tuple(2*x for x in B)
L = tuple(3*x for x in B)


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
SHIFTS = (0,5,8,13,16,21)


def source_layer(i):
    return (i+3*(i%2))//2 % 4


def target_layer(i):
    return (i+5*(i%2))//2 % 2


def canonical(x,i):
    # Send the i-th shift to 1 using an element of the order-24 group.
    t = rot(x,-i)
    return bar(t) if i%2 else t


def boundary(which):
    if which=='sector':
        # The annulus in the angular interval [-22.5 degrees,37.5 degrees].
        p=[rot(B,-2)]+[rot(A,j)for j in range(-2,3)]+[rot(B,j)for j in range(2,-2,-1)]
        k=[(1,4)]+[(0,j%12)for j in range(-1,3)]+[(1,8)]+[(0,j%12)for j in range(2,-2,-1)]
        return list(zip(p,p[1:]+p[:1],k))
    assert which in ('X','Y')
    rings=[(A,False),(B,True)] if which=='X' else [(L,False),(A,True),(B,False)]
    ans=[]
    for q,rev in rings:
        for i in range(24):
            a,b=rot(q,i-1),rot(q,i)
            ans.append((b,a,(0,i%12)) if rev else (a,b,(0,i%12)))
    return ans


def check_parameters():
    for j,x in enumerate(U):
        assert bar(x)==U[-j] and product(x,bar(x))==ONE
        assert rot(x,1)==U[(j+1)%24]
        assert canonical(x,j)==ONE
    assert B==sub(U[5],U[8]) and B==rot(bar(B),1) and sign(B)>0
    assert SHIFTS==tuple(i for i in range(24) if not source_layer(i))
    for q,r,s in ((B,758,766),(A,1517,1531),(L,2276,2297)):
        assert sign(sub(scale(q,1000),scale(ONE,r)))>0
        assert sign(sub(scale(ONE,s*s),scale(norm2(q),10**6)))>0
    for w in ('X','Y','sector'):
        for a,b,k in boundary(w):
            assert dot2(a,NORMAL[k])==dot2(b,NORMAL[k])
