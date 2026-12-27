"""分圆整数环 Z[U]，U=exp(pi i/10)。"""
if not __debug__:
    raise RuntimeError("复核时请去掉 -O")

ZERO = (0,)*8
ONE = (1,)+(0,)*7


def add(x,y):
    return tuple(a+b for a,b in zip(x,y))


def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))


def scale(x,k):
    return tuple(k*a for a in x)


def neg(x):
    return tuple(-a for a in x)


def rot(x,k):
    """U**10=-1, U**8=U**6-U**4+U**2-1."""
    k %= 20
    if k>=10:
        x,k = neg(x),k-10
    if not k:
        return x
    v = x+(0,0)
    w = neg(v[-k:])+v[:-k]
    a,b,c,d,e,f,g,h,r,s = w
    return a-r,b-s,c+r,d+s,e-r,f-s,g+r,h+s


U = tuple(rot(ONE,k) for k in range(20))


def product(x,y):
    z = [0]*15
    for j,a in enumerate(x):
        if a:
            for k,b in enumerate(y):
                z[j+k] += a*b
    for j in range(14,7,-1):
        z[j-2] += z[j]
        z[j-4] -= z[j]
        z[j-6] += z[j]
        z[j-8] -= z[j]
    return tuple(z[:8])


def bar(x):
    a,b,c,d,e,f,g,h=x
    return a+c,b,-c,-b-h,c-g,b-f,-c-e,-b-d


assert all(bar(U[j])==U[-j] for j in range(20))
assert all(product(U[j],U[k])==rot(U[j],k) for j in range(20) for k in range(20))


def sg(x):
    return (x>0)-(x<0)


def gold(a,b):
    """a+b*phi, where phi=(1+sqrt(5))/2."""
    p = 2*a+b
    if p*b>=0:
        return sg(p+b)
    return sg(p)*sg(p*p-5*b*b)


def coords(x):
    """2Re(x)=a+b*phi+(c+d*phi)*u, u=2cos(pi/10)."""
    return 2*x[0]-x[4]+x[6],x[2]+x[4]-x[6],x[1]-x[3]+x[7],x[3]-x[7]


def sign(x):
    a,b,c,d=coords(x)
    s,t=gold(a,b),gold(c,d)
    if s*t>=0:
        return s or t
    # u^2=2+phi, phi^2=1+phi
    p,q=c*c+d*d,2*c*d+d*d
    return s*gold(a*a+b*b-2*p-q,2*a*b+b*b-p-3*q)


def cross_sign(x,y):
    return sign(rot(product(bar(x),y),-5))


def norm2(x):
    return product(x,bar(x))


SCALE = 40
R = sub(scale(add(U[2],U[-2]),2),add(add(U[1],U[-1]),add(U[3],U[-3])))
assert sign(R)==1 and bar(R)==R
DIRECTIONS = tuple(scale(U[j%20],SCALE) for j in range(40))
RAD = scale(R,SCALE)
H = add(RAD,rot(RAD,1))


def src(i):
    return (i-(i>=20))%5


def proj(x):
    return add(x,rot(bar(x),1))


def point(j,h):
    return rot(scale(RAD,h),j)


def midpoint(j,h):
    return rot(tuple(a*h//2 for a in H),j)


assert all(v%2==0 for v in H)
assert all(proj(point(j,1))==H for j in (0,1))
assert all(proj(midpoint(0,k))==scale(H,k) for k in (5,9,14))
