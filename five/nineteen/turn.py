"""Rational bounds in the two near-rotation boxes, h = 15, 18."""
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]/'oddsmall'))
from verify_constants import check_pi, alternating

if not __debug__:
    raise RuntimeError('assertions required')


@dataclass(frozen=True)
class R:
    lo: Q
    hi: Q

    def __add__(self, b):
        return R(self.lo+b.lo, self.hi+b.hi)

    def __neg__(self):
        return R(-self.hi, -self.lo)

    def __sub__(self, b):
        return self+(-b)

    def __mul__(self, b):
        v = [x*y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return R(min(v), max(v))

    def reciprocal(self):
        assert self.lo > 0
        return R(1/self.hi, 1/self.lo)

    def err(self, x):
        return max(abs(x-self.lo), abs(x-self.hi))


def scalar(x):
    return R(Q(x), Q(x))


@cache
def cospi(a):
    a = Q(a) % 2
    if a > 1:
        return cospi(2-a)
    if a == Q(1, 2):
        return scalar(0)
    if a > Q(1, 2):
        return -cospi(1-a)
    lo = alternating(a*Q('3.141592653589794'), 0, 22)[0]
    hi = alternating(a*Q('3.141592653589793'), 0, 22)[1]
    assert lo <= hi
    u = 10**12
    return R(Q((lo*u).__floor__(), u), Q((hi*u).__ceil__(), u))


def sinpi(a):
    return cospi(Q(1, 2)-a)


@dataclass(frozen=True)
class V:
    x: R
    y: R

    def __add__(self, b):
        return V(self.x+b.x, self.y+b.y)

    def __sub__(self, b):
        return V(self.x-b.x, self.y-b.y)

    def __mul__(self, b):
        return V(self.x*b.x-self.y*b.y, self.y*b.x+self.x*b.y)

    def bar(self):
        return V(self.x, -self.y)

    def dot(self, b):
        return self.x*b.x+self.y*b.y


def expi(a):
    return V(cospi(a), sinpi(a))


def point(j):
    return expi(2*Q(j)/19)


def normal(j):
    return point(j+Q(1, 2))


def run(h):
    assert h in (15, 18)
    L, r, t, ii = expi(Q(2,h)), point(9), point(10), expi(Q(1,2))
    c0 = -sinpi(Q(1,h)-Q(1,19))*sinpi(Q(1,h)).reciprocal()
    C = V(c0, scalar(0))
    T = r*C-C
    v0 = Q(18,19)-Q(2,h)
    if h == 15:
        center = (-212,421,-35,814)
        radii = (3,3,3,2)
        den = 1000
        gap = Q('0.028')
    else:
        center = (-106,210,-18,1672)
        radii = (2,2,2,1)
        den = 2000
        gap = Q('0.006')
    dc, dx, dy, dv = [v.err(Q(m, den))+Q(w, den) for v,m,w in
                       zip((c0,T.x,T.y,scalar(v0)), center, radii)]
    eps = Q('3.142')*dv
    assert eps < Q('0.007') and 19*dv/2 < Q('0.021')
    H = cospi(Q(1,19))

    def margin(z):
        return max(z.dot(normal(i)).lo-H.hi for i in range(19))

    def shift(j, k):
        return C+expi(Q(2*k,h))*(point(j)-C)

    # Euclidean errors at most 2dc for Y, and dx+dy+2dc+(1+|c0|)eps for X.
    for j,k in [(0,1),(1,1),(1,-2),(8,1)]:
        assert margin(shift(j,k)) > gap
    assert 2*dc + Q('0.002') < gap
    err = 2*dc+dx+dy+(1+c0.err(0))*eps
    for j in (8,-8,9,-9):
        assert margin(C+L*L*(point(j)*t-C)) > err+Q('0.001')
    # The two supporting lines at p10 for a rotation of p9.
    dC = point(0)-L
    assert dC.dot(normal(9)).hi < 0 and dC.dot(normal(10)).lo > 0

    half = V(scalar('0.5'),scalar(0))
    a = r*ii*(r-t)-half*L.bar()
    b = t*a.bar()-ii*(point(11)-t)
    assert 2*sinpi(Q(1,19)).hi < Q('0.33')
    assert max(a.dot(normal(j)).hi for j in (-2,-1)) < Q('-0.15')
    assert b.dot(normal(10)).lo > Q('0.16')
    assert H.lo-cospi(Q(3,19)).hi > Q('0.10')
    assert a.x.err(0)**2+a.y.err(0)**2 < Q('0.25')**2
    assert (Q('0.25')+Q('0.17')*eps)*eps < Q('0.002')
    print(f'h={h} Y margin > {gap}, X margin after errors > 1/1000, '
          f'angle < 7/1000, x and y strict')


if __name__ == '__main__':
    check_pi()
    for h in (15,18):
        run(h)
