"""Exact 6144-direction input for low_certificate.cpp."""
from fractions import Fraction as Q
from math import factorial

S=2**20
p=Q(314159265358979323846,10**20)
tol=Q(1,10**15)


def atan(n):
    t=sum(Q((-1)**i,(2*i+1)*n**(2*i+1)) for i in range(30))
    return t,t+Q(1,61*n**61)


def coord(x,j):
    y=sum((-1)**(i//2)*x**i/factorial(i) for i in range(j,31,2))
    return (-1 if y<0 else 1)*int(S*max(0,abs(y)-tol))


assert __debug__
a,b=atan(5)
c,d=atan(239)
assert p<16*a-4*d<16*b-4*c<p+Q(1,10**20)
assert (p+Q(1,10**20))**31/factorial(31)+Q(1,10**20)<tol
assert 2*(1+2*S*tol)**2<4 and (p+Q(1,10**20))*S/96<34315
print(S,0)
for k in range(1,6144):
    x=p*((k+3072)%6144-3072)/3072
    print(coord(x,0),coord(x,1))
