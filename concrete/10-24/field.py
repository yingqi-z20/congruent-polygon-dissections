"""Exact arithmetic for z = a + b*f + (c + d*f)*U, U=exp(pi*i/5), f=U+U**-1."""
if not __debug__:
    raise RuntimeError("Do not use -O. Assertions implement verification.")

def add(x,y):
    return x[0]+y[0], x[1]+y[1]


def sub(x,y):
    return x[0]-y[0], x[1]-y[1]


def mul(x,y):
    a,b=x
    c,d=y
    return a*c+b*d, a*d+b*c+b*d


def neg(x):
    return -x[0], -x[1]


def times(q,x):
    return q*x[0], q*x[1]


def fmul(x):
    return x[1], x[0]+x[1]


def sign(x):
    a,b=x
    u=2*a+b
    if u*b>=0:
        return (u+b>0)-(u+b<0)
    return (1 if u>0 else -1)*(1 if u*u>5*b*b else -1)


def plus(x,y):
    return add(x[0],y[0]), add(x[1],y[1])


def minus(x,y):
    return sub(x[0],y[0]), sub(x[1],y[1])


def scale(q,x):
    return times(q,x[0]),times(q,x[1])


def rot(k,x):
    a,b=x
    for _ in range(k%10):
        a,b=neg(b),add(a,fmul(b))
    return a,b


def mirror(x):
    return add(x[0],fmul(x[1])),neg(x[1])


def norm(x):
    a,b=x
    return add(add(mul(a,a),mul(b,b)),fmul(mul(a,b)))


def cross(x,y):
    a,b=x
    c,d=y
    return sub(mul(a,d),mul(b,c))


def hx(d,x):
    # d=0: 2 Re(z). d=1: 2 Re(z/(1+U)).
    a,b=x
    return add(a,b) if d else add(times(2,a),fmul(b))


def hy(d,x):
    # d=0: Im(z)/sin(36 deg). d=1: Im(exp(-pi*i/10)*z)/sin(18 deg).
    a,b=x
    return sub(b,a) if d else b


O=((0,0),(0,0))
E=((1,0),(0,0))
V=((3,-1),(5,1))
DIRECTIONS=tuple(rot(k,z) for z in (V,mirror(V)) for k in range(10))
HUE=tuple((k+(k>=10))%5 for k in range(20))
BORDER=((11,-1),(5,0))
CORNER=minus(scale(5,E),rot(-2,E))
