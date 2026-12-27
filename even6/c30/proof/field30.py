"""Exact arithmetic for the 30-to-25 certificate."""
from math import gcd,lcm
from functools import lru_cache

ZERO = (0,)*8
ONE = (1,)+(0,)*7
L = (-1, 0, 2, 2, 0, 0, 0, -2)
A = (1, 2, 0, -1, 0, -1, -1, 2)
G = (2, 1, -1, -1, 0, 0, 1, 0)
B = (2, -1, 0, 0, -1, 0, 1, 0)
H = (-1, 0, 1, 0, 1, 1, -1, -1)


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


N=add(ONE,U[1])
NORMAL={(0,k):rot(N,k) for k in range(15)}


def boundary(which):
    ans=[]
    for j in range(30):
        if which=='Y':
            ans.append((rot(L,j),rot(L,j+1),(0,j%15)))
        for a,b,rev in ((A,G,which=='Y'),(B,H,which=='X')):
            x,y,z=rot(a,j),rot(b,j),rot(a,j+1)
            for p,q,k in ((x,y,j-1),(y,z,j+1)):
                if rev:p,q=q,p
                ans.append((p,q,(0,k%15)))
    return ans


def check_parameters():
    for j,x in enumerate(U):
        assert bar(x)==U[-j] and product(x,bar(x))==ONE
        assert sign(x)==(1 if j<=7 or j>=23 else -1)
    assert L==bar(L) and sign(L)>0 and norm2(L)==scale(ONE,5)
    for a,b,lo,hi in ((A,G,1547,1574),(B,H,661,673)):
        assert a==bar(a) and sign(a)>0 and b==rot(bar(b),1)
        assert cross_sign(a,b)==1 and cross_sign(b,rot(a,1))==1
        assert sub(rot(a,1),b)==rot(sub(b,a),2)
        assert dot2(a,N)==dot2(b,rot(N,-1))==dot2(b,rot(N,1))
        assert sign(sub(scale(a,1000),scale(ONE,lo)))>0
        assert sign(sub(scale(ONE,hi**2),scale(norm2(b),10**6)))>0
    assert sign(sub(scale(norm2(add(L,rot(L,1))),10**6),scale(ONE,4*2223**2)))>0
    def area(w):
        t=ZERO
        for p,q,k in boundary(w):
            assert dot2(p,NORMAL[k])==dot2(q,NORMAL[k])
            r=product(bar(p),q)
            t=add(t,sub(r,bar(r)))
        return t
    assert scale(area('X'),3)==scale(area('Y'),2)


if __name__=='__main__':
    check_parameters()
    print("field and parameters OK")
