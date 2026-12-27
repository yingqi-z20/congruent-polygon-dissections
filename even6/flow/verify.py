"""对正十四边形三十等分路径稿中的数值不等式作有理区间核验。"""
from fractions import Fraction as F
from math import factorial


class I:
    def __init__(self, a, b=None):
        self.a = F(a)
        self.b = F(a if b is None else b)
        assert self.a <= self.b

    def __add__(self, other):
        other = as_interval(other)
        return I(self.a+other.a, self.b+other.b)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.b, -self.a)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = as_interval(other)
        xs = [a*b for a in (self.a, self.b) for b in (other.a, other.b)]
        return I(min(xs), max(xs))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = as_interval(other)
        assert other.a*other.b > 0
        return self * I(1/other.b, 1/other.a)

    def __pow__(self, n):
        assert type(n) is int and n >= 0
        return I(1) if n == 0 else self*(self**(n-1))

    def __lt__(self, other):
        return self.b < as_interval(other).a

    def __gt__(self, other):
        return self.a > as_interval(other).b


def as_interval(x):
    return x if isinstance(x, I) else I(x)


def arctan_inv(n):
    partial = sum(F((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(12))
    return I(partial, partial + F(1, 25*n**25))


# Machin 公式与交错级数上下界
pi = 16*arctan_inv(5) - 4*arctan_inv(239)
assert '3.14159265358' < pi < '3.14159265360'
pi = I('3.14159265358', '3.14159265360')


def trig(angle, odd):
    x = pi * angle / 180
    assert -2 < x < 2
    total = sum((-1)**j * x**(2*j+odd) / factorial(2*j+odd) for j in range(13))
    err = F(2**(25+odd), factorial(25+odd))
    return total+I(-err, err)


def cos(d):
    return trig(d, 0)


def sin(d):
    return trig(d, 1)


def main():
    u = F(180, 56)
    t = I('.72749', '.72751')
    r0, r1 = F('.717'), F('.719')
    outer = F('.9749')
    assert cos(4*u) > outer
    assert F('.7175') * cos(u/2) > r0
    assert F('.7175')**2 < sin(8*u) / (15*sin(u)) < F('.7188')**2
    print('radial bounds verified')

    a = (outer**2-t**2-r1**2)/(2*t*r1)
    b = -t/(2*r1)
    assert -1 < b < a < 0
    assert cos(F(45, 2)) - a*b > 0
    assert (1-a*a)*(1-b*b) < (cos(F(45, 2))-a*b)**2
    assert (1 + t*t-r0*r0)/(2*t) < cos(12*u)
    assert t*t + 1-2*t*cos(4*u) < F('.334')**2
    assert r0*r0+t*t-2*r0*t*cos(4*u) < F('.334')**2
    print('minimum degrees and inward neighbor verified')

    qx, qy = t*(1-cos(8*u)-cos(u)), -t*(sin(8*u)+sin(u))
    ux, uy = t*(1-cos(8*u)-cos(u)+cos(9*u)), t*(-sin(8*u)-sin(u)+sin(9*u))
    q2 = qx*qx+qy*qy
    u2 = ux*ux+uy*uy
    assert F('.7450')**2 < q2 < F('.7452')**2
    assert 2*t*sin(4*u) < '.325'
    assert F('.0181')**2 < u2 < F('.0182')**2
    assert ux < 0 and uy < 0 and qx < 0 and qy < 0
    ranges = [('.022', '.034', '23', '45.5'),
              ('.034', '.118', '45', '56.25'),
              ('.118', '.235', '47', '67.5'),
              ('.235', '.336', '52', '67.5')]
    for row in ranges:
        lo, hi, left, right = map(F, row)
        # Re(exp(i theta) q) 及 Re(exp(i theta) u) 随角度递增
        assert hi**2 + 2*hi*t*cos(left)+t*t < outer**2
        a = qx*cos(left)-qy*sin(left)
        b = qx*cos(right)-qy*sin(right)
        for r in [lo,hi]:
            assert r*r+2*r*b+q2 < outer**2
            assert r*r+2*r*a+q2 > r1*r1
        if not (-a < lo or -a > hi):
            assert q2-a*a > r1*r1
        c = ux*cos(right)-uy*sin(right)
        assert -2*lo*c-u2 > '.00006'
    d2 = u2*(2-2*cos(7*u))
    e2 = d2*(2-2*cos(7*u))
    assert F('.00708')**2 < d2 < F('.00709')**2
    assert F('.00276')**2 < e2 < F('.00277')**2
    assert u2*(2-2*cos(2*u)) < F('.00204')**2
    for x,y in [(t,I(0)), (qx,qy)]:
        ax = ux - x*cos(2*u) + y*sin(2*u)
        ay = uy - x*sin(2*u) - y*cos(2*u)
        assert F('.728')**2 < ax*ax+ay*ay < F('.746')**2
    assert 2*F('.0045')*F('.00708')*cos(F(45,4))-d2 > '.00001'
    assert -sin(F(17,2)) > '-.15'
    assert F('.00709') * sin(u) < '.00041'
    assert t-F('.15')*F('.022')-F('.00041') > r1
    assert F('.00555')**2-F('.00555')*F('.00276')/F('1.415')+d2 < F('.0084')**2
    assert F('.00277')/F('1.414')+F('.00709')/2 < F('.00555')
    assert cos(F(45, 4)) > '.98'
    print('four-edge paths and angular bounds verified')


if __name__ == '__main__':
    main()
