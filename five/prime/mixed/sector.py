"""Exact affine geometry for the large-translation check. Angles in degrees.
A line (a,b,c) is the function (a*l+b*r+c)/2. Points are homogeneous.
All polygons in the subdivision stand for their relative interiors.
"""

from functools import lru_cache
from itertools import product
from math import gcd, lcm


def need(ok, *where):
    if not ok:
        raise ArithmeticError(where)


def point(x, y, z=1):
    need(z != 0)
    g = gcd(x, y, z)
    if z < 0:
        g = -g
    return (x // g, y // g, z // g)


def centre(poly):
    m = lcm(*(p[2] for p in poly))
    return point(*(sum(p[j] * (m // p[2]) for p in poly) for j in range(3)))


def at(w, p):
    return w[0] * p[0] + w[1] * p[1] + w[2] * p[2]


def parts(poly, line):
    # Relative open positive part, zero section, relative open negative part.
    vals = [at(line, p) for p in poly]
    if min(vals) >= 0:
        return (poly, (), ()) if max(vals) > 0 else ((), poly, ())
    if max(vals) <= 0:
        return (), (), poly
    left, mid, right = [], [], []
    for i, p in enumerate(poly):
        a, b = vals[i - 1], vals[i]
        if a * b < 0:
            q = poly[i - 1]
            y = point(*(b * x - a * z for x, z in zip(q, p)))
            if y not in mid:
                mid.append(y)
            if y not in left:
                left.append(y)
            if y not in right:
                right.append(y)
        if b == 0:
            mid.append(p)
        if b >= 0:
            left.append(p)
        if b <= 0:
            right.append(p)
    need(1 <= len(mid) <= 2, (poly, line, mid))
    return tuple(left), tuple(mid), tuple(right)


def add(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def times(k, a):
    return (k * a[0], k * a[1], k * a[2])


def half(a):
    need(all(x % 2 == 0 for x in a))
    return tuple(x // 2 for x in a)


def const(c):
    return (0, 0, 2 * c)


O = const(0)
L = (2, 0, 0)
R = (0, 2, 0)
A = sub(const(90), R)
YMAX = sub(A, times(2, L))
LOW = sub(A, times(3, L))
SMALL = (0, 0, 1)
U0 = const(180)
TURN = const(360)


def roots():
    # (is_y, restriction, sign of beta, sign of gamma, polygon)
    for y in (False, True):
        if y:
            initial = [((45, 0, 4), (36, 0, 1), (36, 18, 1), (45, 270, 4))]
        else:
            initial = [
                ((45, 0, 4), (36, 0, 1), (36, 36, 1), (45, 45, 4)),
                ((45, 45, 4), (36, 36, 1)),
            ]
        for tag, cuts in enumerate(
            [
                [sub(L, const(25))],
                [sub(times(2, L), const(45)), sub(const(7), times(2, R))],
                [sub(times(2, R), L)],
                [sub(L, (0, 0, 39)), sub((0, 0, 41), L), sub(SMALL, R)],
            ]
        ):
            for source in initial:
                poly = source
                for h in cuts:
                    if poly:
                        poly = parts(poly, h)[0]
                if poly:
                    for bs, sg in product((1, -1), repeat=2):
                        yield (y, tag, bs, sg), poly


@lru_cache(None)
def move(bs, sg, j, k):  # X shift
    return sub(times(j * bs, sub(U0, L)), times(2 * k * sg, R))


@lru_cache(None)
def ymove(bs, sg, j, k):
    return sub(times(j * bs, sub(U0, L)), times((2 * k - 1) * sg, R))


def base(x, p, start=0):
    # x(p) - 360*h belongs to [start,start+360)
    n = (at(x, p) - 2 * start * p[2]) // (720 * p[2])
    return sub(x, times(n, TURN))


class Proof:
    """Turn the sampled linear inequalities into conditions on a whole region.
    Either use a solver at the sample or replay its list of unsatisfiable masks.
    """

    def __init__(self, flags, poly):
        self.y, self.tag, self.bs, self.sg = flags
        self.p = centre(poly)
        self.poly = poly
        self.ineq = {}
        self.steps = []

    def when(self, x, strict=False):
        need(at(x, self.p) >= int(strict), self.p, x, strict)
        self.ineq[x] = strict or self.ineq.get(x, False)

    def smaller(self, a, b):
        if at(a, self.p) > at(b, self.p):
            a, b = b, a
        self.when(sub(b, a))
        return a

    def failed(self):
        for w, s in self.ineq.items():
            vals = [at(w, q) for q in self.poly]
            if min(vals) < 0:
                need(max(vals) > 0)
                yield w
            else:
                need(not s or max(vals) > 0)

    def yban(self, phi, j, k):
        # A certificate tests phi+0, the right side of this angle.
        if k == 2:
            h = base(move(self.bs, self.sg, j, 0), self.p, -360)
            return ((times(-1, h), True), (add(h, times(2, phi)), False))
        h = base(add(phi, ymove(self.bs, self.sg, j, k)), self.p, 90)
        return ((sub(h, const(90)), False), (sub(const(270), h), True))

    def ban(self, j, k, side):
        # side=0 denotes a shared sign rule. Otherwise W is the
        # first deficit at which the column is no longer excluded.
        h = move(self.bs, self.sg, j, k)
        if side == 0:
            t = base(h, self.p, -180)
            return add(const(90), t), sub(const(90), t)
        v = base(times(-side, h), self.p)
        return v, half(sub(U0, v))

    def apply_y(self, phi, core):
        self.when(phi)
        self.when(sub(const(90), phi), True)
        for j, k in core:
            for w, s in self.yban(phi, j, k):
                self.when(w, s)
        self.steps.append(("y", phi, core))

    def apply_x(self, m, u, v, core):
        # Cover u up to the next strict upper boundary, including v if possible.
        hi = None
        for j, k, side in core:
            z, a = self.ban(j, k, side)
            self.when(z, True)
            if not side:
                self.when(a, True)
            elif side == self.sg:
                self.when(sub(a, u), True)
                hi = a if hi is None else self.smaller(hi, a)
            else:
                self.when(sub(a, sub(m, u)), True)
        self.steps.append(("x", core))
        if hi is None:
            return
        if at(sub(hi, v), self.p) > 0:
            self.when(sub(hi, v), True)
            return
        self.when(sub(v, hi))
        return hi

    def run(self):
        m = O
        lo = O
        if self.y:
            m = self.smaller(L, YMAX)
            bound = self.test_y(m)
            if bound is not None:
                if at(bound, self.p) == 0:
                    self.when(times(-1, bound))
                    return True
                m = self.smaller(m, bound)
            constraints = [
                sub(times(2, R), L),
                sub(L, const(20)),
                sub(sub(const(180), times(5, L)), times(4, R)),
                LOW,
            ]
            if all(at(w, self.p) > 0 for w in constraints):
                for w in constraints:
                    self.when(w, True)
                lo = LOW
        hi = self.smaller(m, SMALL) if self.tag == 3 else m
        if at(sub(lo, hi), self.p) > 0:
            self.when(sub(lo, hi), True)
            return True
        u = lo
        while True:
            core = self.test_x(m, u)
            if core is None:
                return False
            u = self.apply_x(m, u, hi, core)
            if u is None:
                return True
