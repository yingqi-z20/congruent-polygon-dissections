"""Exact arithmetic in Z[V] and the geometry used in the 20-to-18 certificate."""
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
    """Multiply by V**k. V**10=-1 and V**8=V**6-V**4+V**2-1."""
    k %= 20
    if k >= 10:
        x, k = neg(x), k - 10
    if not k:
        return x
    a = x + (0,) * 2
    b = neg(a[-k:]) + a[:-k]
    return (b[0]-b[8], b[1]-b[9], b[2]+b[8], b[3]+b[9],
            b[4]-b[8], b[5]-b[9], b[6]+b[8], b[7]+b[9])


U = tuple(rot(ONE, j) for j in range(20))


def product(x, y):
    z = [0] * 15
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                z[i+j] += a*b
    for j in range(14, 7, -1):
        z[j-2] += z[j]
        z[j-4] -= z[j]
        z[j-6] += z[j]
        z[j-8] -= z[j]
    return tuple(z[:8])


def bar(x):
    a,b,c,d,e,f,g,h = x
    return (a+c,b,-c,-b-h,c-g,b-f,-c-e,-b-d)


def conjugate(x, k):
    y = ZERO
    for j, a in enumerate(x):
        y = add(y, scale(U[j*k % 20], a))
    return y


def inverse(x):
    """Return (v,d) with v*x=d, using all seven non-identity embeddings."""
    v = ONE
    for k in (3, 7, 9, 11, 13, 17, 19):
        v = product(v, conjugate(x, k))
    q = product(x, v)
    assert q[1:] == ZERO[1:] and q[0] > 0
    g = gcd(q[0], *v)
    return tuple(t//g for t in v), q[0]//g


def sgn(t):
    return (t > 0) - (t < 0)


def s5(a,b):
    """Sign of a+b*sqrt(5)."""
    if a*b>=0:
        return sgn(a+b)
    return sgn(a)*sgn(a*a-5*b*b)


def sign(x):
    """4*Re(x)=a+b*sqrt(5)+(c+d*sqrt(5))*g, g**2=(5+sqrt(5))/2."""
    a,b=4*x[0]+x[2]-x[4]+x[6], x[2]+x[4]-x[6]
    c,d=2*x[1]-x[3]+x[7], x[3]-x[7]
    s,t=s5(a,b),s5(c,d)
    if s*t>=0:
        return s or t
    E=c*c+5*d*d
    return s*s5(2*a*a+10*b*b-5*E-10*c*d,4*a*b-E-10*c*d)


def dot_sign(x, y):
    return sign(product(x, bar(y)))


def cross_sign(x, y):
    return sign(rot(product(bar(x), y), -5))


def norm2(x):
    return product(x, bar(x))


def dot2(x, y):
    p = product(x, bar(y))
    return add(p, bar(p))



N = add(ONE,U[1])
NORMAL = {(m,k):rot(x,k) for m,x in enumerate((ONE,N)) for k in range(10)}
SHIFTS = (0,5,10,15,22,27,32,37)
G,H,J = (add(U[k],U[-k]) for k in (1,2,3))
A = sub(scale(H,3),add(ONE,G))
B = add(sub(add(ONE,G),H),scale(J,2))
C = scale(sub(add(G,H),ONE),2)
L = scale(ONE,6)
P = rot(inverse(N)[0],1)


def src(i):
    return (i-2*(i//20))%5


def dst(i):
    return (i-2*(i//20))%4


def action(z,i):
    return rot(bar(z) if i>=20 else z,i)


def shift(i):
    return U[i%20]


def canonical(z,i):
    w=rot(z,-i)
    return bar(w) if i>=20 else w


def boundary(w):
    assert w in ('X','Y')
    rings=[(A,False),(C,False),(B,True)] if w=='X' else [(L,False),(C,True),(B,False),(A,True)]
    ans=[]
    for r,rev in rings:
        x=product(r,P)
        for j in range(20):
            a,b=rot(x,j-1),rot(x,j)
            ans.append((b,a,(0,j%10)) if rev else (a,b,(0,j%10)))
    return ans


def sector2():
    # Twice the coordinates of the source sector in angles [18,63 degrees].
    for r,rev in ((A,False),(C,False),(B,True)):
        x=scale(product(r,P),2)
        v=[ZERO,rot(r,1)]+[rot(x,j) for j in (1,2,3)]+[ZERO]
        keys=[(0,6),(0,1),(0,2),(0,3),(1,8)]
        for a,b,s in zip(v,v[1:],keys):
            yield (b,a,s) if rev else (a,b,s)


def check_parameters():
    assert product(P,N)==U[1]
    for i,z in enumerate(U):
        assert bar(z)==U[-i] and product(z,bar(z))==ONE
    assert SHIFTS==tuple(i for i in range(40) if not src(i))
    for i in range(40):
        assert canonical(shift(i),i)==ONE
    for q,r,s in ((A,975,976),(B,1817,1818),(C,2520,2521)):
        assert sign(sub(scale(q,1000),scale(ONE,2*r)))>0
        assert sign(sub(scale(ONE,2*s),scale(q,1000)))>0
    assert scale(add(sub(norm2(A),norm2(B)),norm2(C)),9)==scale(norm2(L),4)
    assert all(u%2==0 for z in (sub(A,B),C) for u in z)
    for a,b,k in sector2():
        assert dot2(a,NORMAL[k])==dot2(b,NORMAL[k])
