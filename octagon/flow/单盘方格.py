"""八边形二十二份的单盘，第五节。纯整数定点区间，Python 3.9+。"""
from math import isqrt
from fractions import Fraction

D = 10**15

class I:
    def __init__(self, a, b=None):
        self.lo, self.hi = (a, b) if b is not None else (D*a, D*a)
        assert isinstance(self.lo, int) and isinstance(self.hi, int) and self.lo <= self.hi
    def __neg__(self):
        return I(-self.hi, -self.lo)
    def __add__(self, y):
        y = to(y)
        return I(self.lo+y.lo, self.hi+y.hi)
    __radd__ = __add__
    def __sub__(self, y):
        return self + (-y)
    def __rsub__(self, y):
        return -self + y
    def __mul__(self, y):
        y = to(y)
        w = [a*b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return I(min(w)//D, -(-max(w)//D))
    __rmul__ = __mul__
    def __truediv__(self, y):
        y = to(y)
        assert y.lo > 0
        return self * I(D*D//y.hi, -(-D*D//y.lo))
    def sqrt(self):
        return I(isqrt(self.lo*D), isqrt(self.hi*D)+1)

def to(x):
    return x if isinstance(x, I) else I(x)

def add(*pts):
    return tuple(map(sum, zip(*pts)))

def mul(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c

def dot(x, y):
    return x[0]*y[0]+x[1]*y[1]

s, q = I(2).sqrt(), I(3).sqrt()
a = ((s+q)/11).sqrt()
t = a/(4*((s*q+s)/2-q))
U = [(I(1), I(0))]
for _ in range(23):
    U.append(mul(U[-1], ((s*q+s)/4, (s*q-s)/4)))

def run(nx, m0, cx, cy):
    center = (I(cx)/100000, I(cy)/100000)
    gap = D
    def region(pts, n, j, inside):
        nonlocal gap
        width = a if n == 24 else I(1)
        margins = [[width-dot(p, U[k%24]) for k in range(j, j+24, 24//n)] for p in pts]
        if inside:
            local = min(r.lo for row in margins for r in row)
        else:
            # 必须由同一外法向在参数两端都给出外部。
            local = max(min(-r.hi for r in pair) for pair in zip(*margins))
        assert local > D//12500
        gap = min(gap, local)

    def points(fn):
        return [fn(e) for e in (I(0), I(1)/m0)]

    edges = 0
    for j in (0, 6):
        for x in range(nx-(j == 0)):
            for y in range(2-(j == 6)):
                p = 2*x+1-nx
                r = 2*y-1
                c = add((p, r), U[j])
                edges += 1
                for sig in (-1, 1):
                    def src(e):
                        return add(center, mul((e, I(0)), c), mul(U[j], (sig*e/2, -t)))
                    region(points(src), 24, 0, True)
                    for k in range(j, j+24, 4):
                        ys = points(lambda e: add(src(e), mul(U[k%24], (sig*e/2, t))))
                        if (k-j)%12 == 0:
                            region(ys, 24, 0, False)
                            region(ys, 8, k, True)
                        elif dot(ys[0], ys[0]).hi < D//2:
                            region(ys, 24, 0, True)
                        else:
                            region(ys, 8, k, False)
    # 一个来自下标 3 的额外入边，适用于左下角目标点。
    region(points(lambda e: add(center, ((1-nx)*e, -e), mul(U[3], (-e/2, -t)))), 24, 0, True)
    print(nx, m0, 2*edges, 2*nx+edges, Fraction(gap, D))

if __name__ == '__main__':
    run(2, 72, -49669, 49669)
    run(3, 138, -49523, 49947)
