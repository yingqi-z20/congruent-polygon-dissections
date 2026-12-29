"""Rational checks of the constants in the uniform mixed displacement lemma."""
from fractions import Fraction as Q


def check(flag):
    if not flag:
        raise ArithmeticError("constant bound failed")


def sin_lo(x):
    check(0 <= x <= 1)
    return x - x**3/6


# 3.14 < pi < 22/7. The alternating series for arctan and Machin's formula.
def arctan(n):
    a = sum((-1)**j*Q(1,(2*j+1)*n**(2*j+1)) for j in range(6))
    return a, a+Q(1,13*n**13)


lo, hi = Q("3.14"), Q(22,7)
a,b = arctan(5)
c,d = arctan(239)
check(lo < 16*a-4*d < 16*b-4*c < hi)
m = Q(1,100000)
w = Q(1,20)
u = Q("0.053")
check((w+m+m*m/2)/(1-w)<sin_lo(u))
check((w+m)/(1-w-m)<sin_lo(u))
check(2*u<lo/29 and Q(6,11)<Q("0.55"))
check(Q(1,2)+u/lo+Q(1,31)<Q("0.55"))
check(m/(1-m)<Q("0.00002")<sin_lo(Q("0.0005")))
check(Q("0.05002")<sin_lo(Q("0.052")) and Q("0.052")+2*m<u)
check(Q(2,11)+2*u/lo<Q("0.225"))
check(sin_lo(2*m)>m/(1-w))
check(1-(hi/11)**2/2 > Q("0.95"))
loss = Q("0.085")
check(hi/Q("0.95")/40 < loss)
ratio = ((1+(Q(2,11)+4*hi)*40*m/w)*(1+2*m/w)/(1-loss)
         *(2-w)/(2-(1+loss)*w))
lower = Q(3*45,2*55)
check(ratio < Q("1.22") < lower)
print("mixed displacement: r/c <=",m,"impossible")
print("annular area ratio at most",ratio,"but at least",lower)
