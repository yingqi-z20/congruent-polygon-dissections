"""Small outward-rounded interval operations. No external dependencies.

Decimal endpoints are stored as multiples of 1/10**15. Transcendentals use
Taylor bounds. A floating estimate may suggest an interval for acos, but
both ends are checked using rational arithmetic.
"""
from fractions import Fraction
from math import isqrt, acos as guess_acos, floor
from functools import lru_cache

SCALE = 10**15

def require(condition, why="unproved inequality"):
    if not condition:
        raise ValueError(why)


def raw(lo, hi):
    require(lo <= hi)
    result = object.__new__(I)
    result.lo, result.hi = lo, hi
    return result


def lower(v):
    return v.lo if isinstance(v, I) else int(Fraction(str(v)) * SCALE // 1)


def upper(v):
    return v.hi if isinstance(v, I) else -int(-Fraction(str(v)) * SCALE // 1)


def as_interval(v):
    if isinstance(v, I):
        return v
    if isinstance(v, int):
        return raw(v*SCALE, v*SCALE)
    return cached(str(v))


@lru_cache(maxsize=8192)
def cached(v):
    return I(v)


class I:
    __slots__ = 'lo', 'hi'

    def __init__(self, lo, hi=None):
        self.lo = lower(lo)
        self.hi = upper(lo if hi is None else hi)
        require(self.lo <= self.hi)

    def __add__(self, other):
        y = as_interval(other)
        return raw(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __neg__(self):
        return raw(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-as_interval(other))

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if isinstance(other, int):
            return raw(self.lo*other, self.hi*other) if other >= 0 else (-self)*(-other)
        y = as_interval(other)
        p = self.lo*y.lo, self.lo*y.hi, self.hi*y.lo, self.hi*y.hi
        return raw(min(p)//SCALE, -(-max(p)//SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        y = as_interval(other)
        if y.hi < 0:
            return (-self) / (-y)
        require(y.lo > 0, 'division through zero')
        return raw((self.lo*SCALE)//(y.hi if self.lo >= 0 else y.lo),
                   -((-self.hi*SCALE)//(y.lo if self.hi >= 0 else y.hi)))

    def __rtruediv__(self, other):
        return as_interval(other) / self

    def __pow__(self, n):
        require(isinstance(n, int) and n >= 0)
        if n == 0:
            return I(1)
        if n == 1:
            return self
        b = self if n % 2 else abs(self)
        return raw(b.lo**n // SCALE**(n-1), -(-b.hi**n//SCALE**(n-1)))

    def __abs__(self):
        if self.lo >= 0:
            return self
        if self.hi < 0:
            return -self
        return raw(0, max(-self.lo, self.hi))

    def __lt__(self, other):
        return self.hi < as_interval(other).lo

    def __le__(self, other):
        return self.hi <= as_interval(other).lo

    def __gt__(self, other):
        return self.lo > as_interval(other).hi

    def __ge__(self, other):
        return self.lo >= as_interval(other).hi

    def __repr__(self):
        return f"[{self.lo/SCALE:.12g},{self.hi/SCALE:.12g}]"


def vmax(*args):
    args = list(map(as_interval, args))
    return raw(max(a.lo for a in args), max(a.hi for a in args))


def vmin(*args):
    return -vmax(*[-as_interval(v) for v in args])


def sqrt(x):
    x = as_interval(x)
    require(x.lo >= 0)
    return raw(isqrt(x.lo*SCALE), isqrt(x.hi*SCALE)+1)


def hypot(x, y):
    return sqrt(as_interval(x)**2 + as_interval(y)**2)


# A Machin identity check is included below.
pi = I('3.14159265358979', '3.14159265358980')


def atan_bounds(q):
    # q >= 5. The partial sums ending at odd/even powers in the series index
    # bound arctan(1/q) from below/above.
    a = sum(Fraction((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(14))
    return a, a + Fraction(1, 29*q**29)


def check_pi():
    a,b = atan_bounds(5)
    c,d = atan_bounds(239)
    require(pi.lo < (16*a-4*d)*SCALE and (16*b-4*c)*SCALE < pi.hi)


def trig(x, start):
    x = as_interval(x)
    require(abs(x) <= 3.15)
    # Through degrees 32,33. Even the first possible omitted absolute term
    # 3.15**34 / 34! is below 1e-18.
    a = x*x
    h = I(1)
    for j in range(32+start, 1+start, -2):
        h = 1-a*h/(j*(j-1))
    return (h*x if start else h) + raw(-1,1)


def sin(x):
    return trig(x, 1)


def cos(x):
    return trig(x, 0)


@lru_cache(maxsize=64000)
def acos_end(t):
    if t >= SCALE:
        return raw(0,0)
    if t <= -SCALE:
        return pi
    y = guess_acos(t/SCALE)
    p = floor(SCALE*y)
    for pad in (10**5, 10**7, 10**9, 10**11):
        lo, hi = max(0, p-pad), min(pi.lo, p+pad)
        if lo == 0 or cos(raw(lo,lo)).lo > t:
            # With t close to -1 we can also certify the upper end by pi.
            if hi == pi.lo:
                return raw(lo, pi.hi)
            if cos(raw(hi,hi)).hi < t:
                return raw(lo, hi)
    raise ValueError('ambiguous acos bound')


def acos(x):
    """acos clipped to its closed domain."""
    x = as_interval(x)
    return raw(acos_end(x.hi).lo, acos_end(x.lo).hi)


def asin(x):
    x = as_interval(x)
    require(abs(x) < 1)
    return pi/2 - acos(x)


if __name__ == '__main__':
    check_pi()
    print('pi', pi, 'cos(pi)', cos(pi), 'sin(pi/2)', sin(pi/2))
