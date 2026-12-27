"""Exact arithmetic in Z[V] and the geometry used in the 24-to-20 certificate."""
from math import gcd, lcm
from functools import lru_cache

ZERO = (0,) * 8
ONE = (1,) + (0,) * 7
L = (-1, 3, -2, 2, 1, -1, 0, -1)
A = (1, 0, 0, 0, 0, 1, 0, -1)
G = (0, 1, 0, 0, 1, -1, 1, -1)
B = (-1, 0, 2, 0, 0, 0, -1, 0)
H = (-1, 1, 0, 0, 2, -2, 1, -1)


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


def in_gamma(x):
    y = add(x, rot(x, 3))
    z = add(y, rot(y, 6))
    if any(a % 2 for a in z):
        return False
    t = tuple(a//2 for a in z)
    assert x == sub(t, rot(t, 3))
    return True


N = rot(sub(rot(L, 1), L), -7)
NORMAL = {(m, k):rot(x, k) for m, x in enumerate((ONE, N)) for k in range(12)}


def boundary(which):
    """Return oriented edges (start, end, slope) of X or Y, in unscaled coordinates."""
    ans = []
    for j in range(24):
        if which == 'Y':
            ans.append((rot(L,j), rot(L,j+1), (1, (j+1)%12)))
        for a, b, rev in ((A, G, which == 'Y'), (B, H, which == 'X')):
            x, y, z = rot(a, j), rot(b, j), rot(a, j+1)
            for p, q, k in ((x,y,j+1), (y,z,j)):
                if rev:
                    p, q = q, p
                ans.append((p, q, (0, k%12)))
    return ans


def check_parameters():
    for j, x in enumerate(U):
        assert bar(x) == U[-j]
        assert product(x, bar(x)) == ONE
        assert rot(x, 1) == U[(j+1)%24]
    assert all(in_gamma(x) for x in (L, A, G, B, H))
    assert bar(A) == A and bar(B) == B
    assert sign(A) == sign(B) == 1
    for a, b in ((A,G), (B,H)):
        assert b == rot(bar(b), 1)
        assert cross_sign(a,b) == 1 and cross_sign(b,rot(a,1)) == 1
        assert dot2(a,U[1]) == dot2(b,U[1]) == dot2(b,ONE) == dot2(rot(a,1),ONE)
        assert sub(rot(a,1),b) == rot(sub(b,a),-1)
    for w in ('X','Y'):
        for p,q,k in boundary(w):
            assert dot2(p,NORMAL[k]) == dot2(q,NORMAL[k])
    def twice_area(w):
        t = ZERO
        for p,q,_ in boundary(w):
            r = product(bar(p),q)
            t = add(t,sub(r,bar(r)))
        return t
    assert scale(twice_area('X'),3) == scale(twice_area('Y'),2)
    assert b_inside_bounds()


def b_inside_bounds():
    # B<.733, A<1.518; apothems of the two star polygons exceed .707 and 1.465.
    for x, y, lo, hi in ((B,H,707,733), (A,G,1465,1518)):
        assert sign(sub(scale(ONE,hi), scale(x,1000))) > 0
        assert sign(sub(scale(y,1000), scale(ONE,lo))) > 0
        assert sign(sub(norm2(x),norm2(y))) > 0
    # Squared apothem of D is |L+VL|^2/4.
    assert sign(sub(scale(norm2(add(L,rot(L,1))),10**6),scale(ONE,4*2065**2))) > 0
    return True


if __name__ == '__main__':
    check_parameters()
    print('field and parameters OK')
