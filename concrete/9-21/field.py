"""Z[U], U=exp(pi*i/9), g=U+1/U, g^3=3g+1.
Point coordinates are multiplied by 18.
Only Python integers are used.
"""
if not __debug__:
    raise RuntimeError("请保留断言，去掉 -O")

O = (0, 0, 0)
E = (1, 0, 0)
G = (0, 1, 0)
W = E
Q = 10**14
L = 187938524157181


def cubic(p, q):
    return p**3 - 3*p*q**2 - q**3


assert Q < L < 2*Q and cubic(L, Q) < 0 < cubic(L+1, Q)


def sg(x):
    """Strict sign in the selected real embedding."""
    a, b, c = x
    if not (a or b or c):
        return 0
    p, q = L, Q
    while True:
        t = (a*q + b*p)*q + c*p*p
        err = abs(b)*q + abs(c)*(2*p+1)
        if abs(t) > err:
            return 1 if t > 0 else -1
        p, q = 2*p, 2*q
        if cubic(p+1, q) < 0:
            p += 1


def estimate(x):
    return (x[0]*Q + x[1]*L)*Q + x[2]*L*L


def plus(x, y):
    a,b,c = x
    d,e,f = y
    return a+d, b+e, c+f


def minus(x, y):
    a,b,c = x
    d,e,f = y
    return a-d, b-e, c-f


def times(k, x):
    return k*x[0], k*x[1], k*x[2]


def mul(x, y):
    a,b,c = x
    d,e,f = y
    h, k = b*f+c*e, c*f
    return a*d+h, a*e+b*d+3*h+k, a*f+b*e+c*d+3*k


ZERO = O + O
ONE = E + O
U = O + E


def add(x, y):
    a,b,c,d,e,f = x
    h,i,j,k,l,m = y
    return a+h, b+i, c+j, d+k, e+l, f+m


def sub(x, y):
    a,b,c,d,e,f = x
    h,i,j,k,l,m = y
    return a-h, b-i, c-j, d-k, e-l, f-m


def scale(k, x):
    a,b,c,d,e,f = x
    return k*a, k*b, k*c, k*d, k*e, k*f


def by(r, x):
    return mul(r, x[:3]) + mul(r, x[3:])


def bar(x):
    a,b,c,d,e,f = x
    return a+f, b+d+3*f, c+e, -d, -e, -f


def dot2(x):
    a,b,c,d,e,f = x
    return 2*a+f, 2*b+d+3*f, 2*c+e


def norm(x):
    a,b = x[:3], x[3:]
    return plus(plus(mul(a,a),mul(b,b)),mul(G,mul(a,b)))


def rot(j, x):
    """Multiply by U^j, using U^2=gU-1, U^9=-1."""
    j %= 18
    if j >= 9:
        x = scale(-1, x)
        j -= 9
    a,b,c,d,e,f = x
    if j <= 4:
        for _ in range(j):
            a,b,c,d,e,f = -d,-e,-f,a+f,b+d+3*f,c+e
    else:
        for _ in range(9-j):
            a,b,c,d,e,f = d+c,e+a+3*c,f+b,-a,-b,-c
        return -a,-b,-c,-d,-e,-f
    return a,b,c,d,e,f


def height(j, x):
    return dot2(rot(j,x))


# Coordinates in the basis 1,g,g^2,U,gU,g^2 U.
# Heights are 18 * 2 Re(U^j x_actual).
LENGTH = times(18, W)
R0 = (-1, -1, 1)
D = times(7,R0)
HEIGHTS = (8, 11, -6), (9, 13, -9), (-4, -7, 6), (3, 3, -1)
A,B,C,H = (times(9,t) for t in HEIGHTS)
TA,TB,TC,TH = (times(2,t) for t in (A,B,C,H))
GA,GB,GC,GH = HEIGHTS
assert all((x-y)%2==0 for x,y in zip(GA,GC))
assert all((x-y)%2==0 for x,y in zip(GB,GH))
assert minus(plus(mul(GA,GA),mul(GC,GC)),plus(mul(GB,GB),mul(GH,GH)))==times(14,mul((0,2,1),mul(R0,R0)))
T = times(18,mul(D,G))
assert sg(B)>0 and sg(minus(C,B))>0 and sg(minus(H,C))>0 and sg(minus(A,H))>0
V = by((6,6,6), sub(scale(2,U), G+O))
assert sub(rot(-1,V),rot(1,V)) == scale(18, ONE)
assert bar(V) == scale(-1,V)
assert all(rot(j, U) == rot(j+1, ONE) for j in range(18))
STEPS = tuple(rot(j, V) for j in range(18)) + tuple(rot(j, bar(V)) for j in range(18))
HUE = tuple((j-1*int(j>=18))%3 for j in range(36))


def tip(r):
    """Endpoint on the ray at 10 degrees, real coordinate r."""
    x = by(mul(r, (2,-4,2)), add(ONE,U))
    assert all(v%3 == 0 for v in x)
    p = tuple(v//3 for v in x)
    assert add(p,rot(-1,p)) == scale(2,r+O)
    return p


OUTER = times(18,D)+O
TRAPS = ((B+O,C+O,tip(C),tip(B)), (H+O,A+O,tip(A),tip(H)))
assert sg(minus(T,TA))>0
H1,H2 = 5,34
