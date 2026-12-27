"""正二十边形 28 等分的精确算术。只需 Python 标准库。"""
if not __debug__:
    raise RuntimeError("请去掉 -O，复核须启用断言。")

ONE=(1,0,0,0)
F=(-4,2,2,-1)
ZERO=(0,)*8
T=(0,1,0,0)

def add(x,y):
    return tuple(a+b for a,b in zip(x,y))

def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))

def mul(t,x):
    return tuple(t*a for a in x)

def times(x,y):
    # u^4=5u²-5
    a,b,c,d=x
    e,f,g,h=y
    l=b*h+c*g+d*f+5*d*h
    m=c*h+d*g
    return (a*e-5*l,a*f+b*e-5*m,
            a*g+b*f+c*e+5*l-5*d*h,a*h+b*g+c*f+d*e+5*m)

def of_real(x):
    return x+(0,0,0,0)

def rot(j,x):
    t=j%20
    if t>=10:
        t-=10
        x=mul(-1,x)
    a,b,c,d,e,f,g,h=x
    for i in range(t):
        a,b,c,d,e,f,g,h=-e,-f,-g,-h,a-5*h,b+e,c+f+5*h,d+g
    return a,b,c,d,e,f,g,h

def bar(x):
    a,b,c,d,e,f,g,h=x
    return a-5*h,b+e,c+f+5*h,d+g,-e,-f,-g,-h

def proj(x):
    # L(z)=2Re(z/(1+U))。
    a,b,c,d,e,f,g,h=x
    return a+e,b+f,c+g,d+h

def norm2(x):
    a,b=x[:4],x[4:]
    return add(add(times(a,a),times(b,b)),times(T,times(a,b)))

Q=10**15
L=1902113032590307

def quartic(p,q):
    return p**4-5*p*p*q*q+5*q**4

assert 19*Q<10*L<20*Q and quartic(L,Q)<0<quartic(L+1,Q)

def raw(x):
    a,b,c,d=x
    return ((a*Q+b*L)*Q+c*L*L)*Q+d*L**3

def sign(x):
    a,b,c,d=x
    if not (a or b or c or d):
        return 0
    p,q=L,Q
    while True:
        t=((a*q+b*p)*q+c*p*p)*q+d*p**3
        if abs(t)>(abs(b)+4*abs(c)+12*abs(d))*q*q:
            return 1 if t>0 else -1
        p,q=2*p,2*q
        if quartic(p+1,q)<0:
            p+=1

SCALE=40
R=mul(SCALE,F)
V=of_real(mul(SCALE,ONE))
DIRECTIONS=tuple(rot(j,V) for j in range(20))*2
B,A,D=tuple(mul(i,R) for i in (5,9,14))
assert sign(F)>0 and sign(sub(ONE,F))>0

K=2

def ids(layer):
    return tuple(layer+5*t for t in range(4))+tuple(
        20+(layer+K+5*t)%20 for t in range(4))
