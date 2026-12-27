"""正二十四边形 28 等分。分圆算术改编自 even6/c24/proof/field24.py。"""
if not __debug__:
    raise RuntimeError("请去掉 -O，复核需要启用 assert")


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
    """乘 U**k。使用 U**12=-1 和 U**8=U**4-1。"""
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


def sgn(t):
    return (t > 0) - (t < 0)


def s2(a, b):
    """a+b*sqrt(2) 的符号。"""
    if a*b >= 0:
        return sgn(a+b)
    return sgn(a) * sgn(a*a-2*b*b)


def sign(x):
    """用 4*Re(x)=a+b*sqrt(2)+(c+d*sqrt(2))*sqrt(3) 计算实部符号。"""
    a, b = 4*x[0]+2*x[4], x[1]+2*x[3]-x[5]+x[7]
    c, d = 2*x[2], x[1]+x[5]-x[7]
    s, t = s2(a,b), s2(c,d)
    if s*t >= 0:
        return s or t
    return s * s2(a*a+2*b*b-3*c*c-6*d*d, 2*a*b-6*c*d)


def cross_sign(x, y):
    return sign(rot(product(bar(x), y), -6))


def norm2(x):
    return product(x, bar(x))



# All points are scaled by SCALE, while radii are in units of R.
SCALE = 48
R = add(U[5],U[19])
assert sign(R)==1 and bar(R)==R
V = add(ONE,U[1])
assert rot(bar(V),1)==V
DIRECTIONS = tuple(scale(rot(u,j),SCALE) for u in (V,bar(V)) for j in range(24))
RAD = scale(R,SCALE)
H = product(RAD,V)
def src(i):
    return (i-3*(i>=24))%4

def proj(x):
    return add(x,rot(bar(x),1))

def point(j,h):
    return rot(scale(RAD,h),j)

def midpoint(j,h):
    return rot(scale(H,h//2) if h%2==0 else tuple(a*h//2 for a in H),j)

assert all(not (a%2) for a in H)
assert all(proj(point(j,1))==H for j in (0,1))
assert all(proj(midpoint(0,k))==scale(H,k) for k in (2,5,7))
