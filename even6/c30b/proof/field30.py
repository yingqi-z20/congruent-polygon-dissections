"""Exact arithmetic for the 30-to-18 certificate."""
from math import gcd,lcm
from functools import lru_cache

ZERO = (0,)*8
ONE = (1,)+(0,)*7
B = (-3,0,1,2,2,1,-1,-3)
A = tuple(2*x for x in B)
L = tuple(3*x for x in B)

def add(x,y):
    return tuple(a+b for a,b in zip(x,y))


def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))


def scale(x,k):
    return tuple(a*k for a in x)


def neg(x):
    return tuple(-a for a in x)


def product(x,y):
    z = [0]*15
    for i,a in enumerate(x):
        if a:
            for j,b in enumerate(y):
                z[i+j] += a*b
    for i in range(14,7,-1):
        # V^8 + V^7 - V^5 - V^4 - V^3 + V + 1 = 0.
        a = z[i]
        z[i-1] -= a
        z[i-3] += a
        z[i-4] += a
        z[i-5] += a
        z[i-7] -= a
        z[i-8] -= a
    return tuple(z[:8])


U = [ONE]
for j in range(30):
    U.append(product(U[-1],(0,1,0,0,0,0,0,0)))
assert U.pop()==ONE


@lru_cache(65536)
def rot(x,k):
    return x if k%30==0 else product(U[k%30],x)


def bar(x):
    a,b,c,d,e,f,g,h = x
    return (a-b+c+f-g+h,c+e+h,b+d+g,b+g-h,b-c-h,-c-f-h,-b-e-g,-b+c-d-g+h)


def conjugate(x,k):
    y=ZERO
    for j,a in enumerate(x):
        y=add(y,scale(U[j*k%30],a))
    return y


def inverse(x):
    v=ONE
    for k in (7,11,13,17,19,23,29):
        v=product(v,conjugate(x,k))
    q=product(v,x)
    assert q[1:]==ZERO[1:] and q[0]>0
    g=gcd(q[0],*v)
    return tuple(t//g for t in v),q[0]//g


def poly(p,q):
    return p**4 + p**3*q - 4*p**2*q**2 - 4*p*q**3 + q**4


def refine(p,q):
    t=2*p+1
    return (t if poly(t,2*q)<0 else t-1,2*q)


# t=V+V^{-1} lies in (19/10,2), where the quartic is increasing.
assert poly(19,10)<0<poly(20,10)
P,Q=19,10
for _ in range(92):
    P,Q=refine(P,Q)


def sign(x):
    """Sign of Re(x) by integer interval evaluation of 2*Re(x)."""
    a,b,c,d,e,f,g,h=x
    a,b,c,d=2*a-2*c+e+f-g-2*h, b-3*d+4*e-3*g+3*h,c+h,d-e+g-h
    if a==b==c==d==0:
        return 0
    p,q=P,Q
    while True:
        lo=hi=d
        for i,z in enumerate((c,b,a),1):
            lo=(p+(lo<0))*lo+z*q**i
            hi=(p+(hi>0))*hi+z*q**i
        if lo>0:return 1
        if hi<0:return -1
        p,q=refine(p,q)


def dot_sign(x,y):
    return sign(product(x,bar(y)))


def cross_sign(x,y):
    # Re((V^{-1}-V)*conj(x)*y) has the sign of the cross product.
    return sign(product(sub(U[-1],U[1]),product(bar(x),y)))


def norm2(x):
    return product(x,bar(x))


def dot2(x,y):
    p=product(x,bar(y))
    return add(p,bar(p))


def isign(z):
    return cross_sign(ONE,z)


def imag_cmp(z,m):
    # Compare Im(z) with integer m, including cases where i is not in Q(V).
    t=isign(z)
    if not m:
        return t
    if not t or t*m<0:
        return 1 if m<0 else -1
    d=sub(z,bar(z))
    return t*sign(sub(norm2(d),scale(ONE,4*m*m)))


N=add(ONE,U[1])
NORMAL={(m,k):rot(y,k) for m,y in enumerate((ONE,N)) for k in range(15)}
SHIFTS=(0,10,20,39,49,59)


def src(i):
    return (i-9*(i//30))%10


def dst(i):
    return i%5


def shift(i):
    return U[(i+2-4*(i//30))%30]


def action(y,i):
    return rot(bar(y) if i>=30 else y,i)


def canonical(x,i):
    return action(x,i) if i>=30 else rot(x,-i)


def sector2():
    # Twice the coordinates of the annular sector between 54 and 114 degrees.
    def vertex(x,t):
        return add(rot(x,t//2),rot(x,(t+1)//2))
    a=[9,10,12,14,16,18,19]
    p=[vertex(B,9)]+[vertex(A,t) for t in a]+[vertex(B,t) for t in a[:0:-1]]
    k=[(0,12)]+[(1,j) for j in range(4,10)]+[(0,2)]+[(1,j) for j in range(9,3,-1)]
    return list(zip(p,p[1:]+p[:1],k))


def boundary(which):
    assert which in ('X','Y')
    rings=[(A,False),(B,True)] if which=='X' else [(L,False),(A,True),(B,False)]
    ans=[]
    for q,rev in rings:
        for i in range(30):
            a,b=rot(q,i),rot(q,i+1)
            ans.append((b,a,(1,i%15)) if rev else (a,b,(1,i%15)))
    return ans


def check_parameters():
    for k,x in enumerate(U):
        assert bar(x)==U[-k] and norm2(x)==ONE
        assert rot(x,1)==U[(k+1)%30]
    assert B==bar(B) and product(B,add(U[4],U[-4]))==ONE and sign(B)>0
    assert tuple(i for i in range(60) if src(i)==0)==SHIFTS
    for i in range(60):
        assert canonical(shift(i),i)==U[2]
    for q,r,s in ((B,743,748),(A,1486,1495),(L,2229,2242)):
        assert sign(sub(scale(product(norm2(q),norm2(N)),10**6),scale(ONE,4*r*r)))>0
        assert sign(sub(scale(ONE,s*s),scale(norm2(q),10**6)))>0
    for a,b,k in boundary('X')+boundary('Y')+sector2():
        assert dot2(a,NORMAL[k])==dot2(b,NORMAL[k])
