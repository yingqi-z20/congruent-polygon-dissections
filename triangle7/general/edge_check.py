#!/usr/bin/env python3
"""Exact checks of the signed edge measures of section 7.6 of README.md on small examples.

Rational arithmetic throughout.  The rotation of infinite order is
R: x -> z + eps (x - z) with eps = (3 + 4i)/5, which is not a root of unity.

The signed edge measure dX(n) = beta_X(n) - beta_X(-n) is computed in two ways:
  "oracle":   the boundary of the point set X is found from a membership test
              (points on both sides of every elementary segment of every
              supporting line);
  "additive": the sum over the individual simple polygons of their own
              oriented edges.
Their agreement is the additivity for unions with disjoint interiors.  A pair
of overlapping squares is included as a control: there the two must differ.

Then, for W = D1 u R D1 with disjoint interiors (five shapes D1):
  (i)   d(RX)(eps n) = R_* dX(n)  and  dW(n) = dD1(n) + R_* dD1(conj(eps) n);
  (ii)  relation (7.5): for every maximal run [a, b] of consecutive integers
        in I_1(n),   sum_{k=a}^{b+1} (-1)^k R^{-k}_* dW(eps^k n) = 0;
        without the signs it fails (control);
  (iii) Proposition 7.5(2): I(n) is contained in I_1(n) u (I_1(n) + 1),
        min I = min I_1, max I = max I_1 + 1, and for every maximal run [a, b]
        of I_1(n) the boundary of W in the orbit a consists exactly of the
        edges of D1 in that orbit, and in the orbit b + 1 exactly of those of
        D2 = R D1 (the fourth shape has I_1 = {0, 2}, two runs; in the fifth
        D1 and R D1 share part of an edge and also touch at a vertex, and
        I_1 = {-1, 0, 2} for two directions);
  (iv)  Proposition 7.5(1): no sampled circle about z lies in W (floating point).

Limits of this script.  The shapes have no threefold symmetry and the orbits
are taken modulo {+1, -1} instead of mu_6 (a rotation by 120 degrees is not
rational), so runs of length 1 and 2 occur here.  The step of Proposition
7.5(3) that uses Lemma 7.4 is not exercised; no instance of (7.3) is known.

Standard library only.  Exit status 0 if every check passes.
"""
from fractions import Fraction as Fr
from math import gcd
import sys

fails = 0
def check(name, ok, extra=''):
    global fails
    fails += (not ok)
    print(f'{"ok  " if ok else "FAIL"} {name} {extra}')

# ---------------- basic exact geometry ----------------
def sub(a, b): return (a[0] - b[0], a[1] - b[1])
def add(a, b): return (a[0] + b[0], a[1] + b[1])
def dot(a, b): return a[0] * b[0] + a[1] * b[1]
def cross(a, b): return a[0] * b[1] - a[1] * b[0]
def scale(s, a): return (s * a[0], s * a[1])

def primitive(v):
    """primitive integer vector in the direction of the rational vector v"""
    x, y = Fr(v[0]), Fr(v[1])
    l = x.denominator * y.denominator // gcd(x.denominator, y.denominator)
    a, b = int(x * l), int(y * l)
    g = gcd(abs(a), abs(b))
    assert g > 0
    return (a // g, b // g)

EPS = (Fr(3, 5), Fr(4, 5))
def cmul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def cconj(a): return (a[0], -a[1])
def cpow(a, k):
    if k < 0: return cpow(cconj(a), -k)          # |a| = 1
    r = (Fr(1), Fr(0))
    for _ in range(k): r = cmul(r, a)
    return r

def make_R(z, k=1):
    e = cpow(EPS, k)
    return lambda x: add(z, cmul(e, sub(x, z)))

def area2(poly):
    return sum(cross(poly[i], poly[(i + 1) % len(poly)]) for i in range(len(poly)))

def ccw(poly):
    return poly if area2(poly) > 0 else poly[::-1]

class OnBoundary(Exception): pass

def pip(pt, poly):
    """exact point in simple polygon (even-odd); raises if pt is on the boundary"""
    x, y = pt
    inside = False
    n = len(poly)
    for i in range(n):
        a, b = poly[i], poly[(i + 1) % n]
        # on segment?
        if cross(sub(b, a), sub(pt, a)) == 0 and dot(sub(pt, a), sub(pt, b)) <= 0:
            raise OnBoundary
        if (a[1] > y) != (b[1] > y):
            # x coordinate of the intersection of the edge with the horizontal line through pt
            xi = a[0] + (y - a[1]) * (b[0] - a[0]) / (b[1] - a[1])
            if xi > x: inside = not inside
    return inside

def member(pt, polys):
    return any(pip(pt, p) for p in polys)

# ---------------- lines and measures ----------------
def line_key(a, b):
    d = sub(b, a)
    N = primitive((-d[1], d[0]))
    if N[0] < 0 or (N[0] == 0 and N[1] < 0): N = (-N[0], -N[1])
    return (N[0], N[1], dot(N, a))
def tparam(key, pt):
    return -key[1] * pt[0] + key[0] * pt[1]          # <T, pt>, T = (-Ny, Nx)
def point_on(key, t):
    N = (key[0], key[1]); nn = dot(N, N)
    # x = (h N + t T)/|N|^2
    return ((key[2] * N[0] - t * N[1]) / nn, (key[2] * N[1] + t * N[0]) / nn)

class Measure:
    """integer-weighted sum of arc-length measures on segments, in canonical form"""
    def __init__(self, pieces=()):
        self.pieces = []                 # (a, b, weight)
        for a, b, w in pieces:
            if w and a != b: self.pieces.append((a, b, w))
    def __add__(self, o): return Measure(self.pieces + o.pieces)
    def __neg__(self): return Measure([(a, b, -w) for a, b, w in self.pieces])
    def __sub__(self, o): return self + (-o)
    def times(self, s): return Measure([(a, b, s * w) for a, b, w in self.pieces])
    def push(self, g): return Measure([(g(a), g(b), w) for a, b, w in self.pieces])
    def canon(self):
        lines = {}
        for a, b, w in self.pieces:
            k = line_key(a, b)
            t1, t2 = sorted((tparam(k, a), tparam(k, b)))
            lines.setdefault(k, []).append((t1, t2, w))
        out = {}
        for k, segs in lines.items():
            ts = sorted({t for s in segs for t in s[:2]})
            res = []
            for i in range(len(ts) - 1):
                lo, hi = ts[i], ts[i + 1]
                w = sum(s[2] for s in segs if s[0] <= lo and hi <= s[1])
                if w:
                    if res and res[-1][1] == lo and res[-1][2] == w:
                        res[-1] = (res[-1][0], hi, w)
                    else:
                        res.append((lo, hi, w))
            if res: out[k] = tuple(res)
        return out
    def is_zero(self): return not self.canon()
    def __eq__(self, o): return self.canon() == o.canon()
    def mass2(self):
        """sum of weight * squared length (crude size indicator)"""
        return sum(w * dot(sub(b, a), sub(b, a)) for a, b, w in self.pieces)

def outer_normal_ccw(a, b):
    d = sub(b, a)
    return primitive((d[1], -d[0]))       # right-hand normal of a CCW contour

def edges_additive(polys):
    """path 2: all oriented edges of the individual polygons: (a, b, outer normal)"""
    out = []
    for p in polys:
        p = ccw(p)
        for i in range(len(p)):
            a, b = p[i], p[(i + 1) % len(p)]
            out.append((a, b, outer_normal_ccw(a, b)))
    return out

def line_intersection(k1, k2):
    den = k1[0] * k2[1] - k1[1] * k2[0]
    if den == 0: return None
    x = (k1[2] * k2[1] - k1[1] * k2[2]) / Fr(den)
    y = (k1[0] * k2[2] - k1[2] * k2[0]) / Fr(den)
    return (x, y)

def boundary_oracle(polys, delta):
    """path 1: boundary pieces (a, b, outer normal) of the union as a point set"""
    keys = set()
    verts = []
    for p in polys:
        for i in range(len(p)):
            keys.add(line_key(p[i], p[(i + 1) % len(p)]))
            verts.append(p[i])
    keys = sorted(keys)
    out = []
    for k in keys:
        N = (k[0], k[1]); nn = dot(N, N)
        ts = set()
        for k2 in keys:
            if k2 == k: continue
            x = line_intersection(k, k2)
            if x is not None: ts.add(tparam(k, x))
        for v in verts:
            if dot(N, v) == k[2]: ts.add(tparam(k, v))
        ts = sorted(ts)
        for i in range(len(ts) - 1):
            m = point_on(k, (ts[i] + ts[i + 1]) / 2)
            off = scale(Fr(delta) / nn, N)
            plus = member(add(m, off), polys)
            minus = member(sub(m, off), polys)
            if plus == minus: continue
            a, b = point_on(k, ts[i]), point_on(k, ts[i + 1])
            out.append((a, b, N if minus else (-N[0], -N[1])))
    return out

def signed_measure(edges, n):
    """dX(n) from a list of (a, b, outer normal)"""
    n = primitive(n)
    neg = (-n[0], -n[1])
    return Measure([(a, b, 1 if nu == n else -1) for a, b, nu in edges if nu in (n, neg)])

def area_from_boundary(edges):
    tot = Fr(0)
    for a, b, nu in edges:
        d = sub(b, a)
        left = (-d[1], d[0])
        tot += cross(a, b) if dot(left, nu) < 0 else cross(b, a)
    return tot / 2

def normals(edges): return sorted({nu for _, _, nu in edges})

def test_additivity(name, polys):
    e2 = edges_additive(polys)
    e1 = boundary_oracle(polys, Fr(1, 10**6))
    e1b = boundary_oracle(polys, Fr(1, 10**9))
    stable = sorted(e1) == sorted(e1b)
    ok = True
    for n in sorted(set(normals(e1)) | set(normals(e2))):
        ok &= signed_measure(e1, n) == signed_measure(e2, n)
    # disjoint interiors <=> area of union = sum of areas
    disj = area_from_boundary(e1) == sum(abs(area2(p)) for p in polys) / 2
    check(f'additivity [{name}]: oracle boundary == sum over pieces', ok and stable and disj,
          f'({len(polys)} polygons, {len(e1)} boundary pieces; disjoint interiors: {disj})')
    # "dX(n) = 0 iff no edge with outer normal +-n": the oracle boundary has an edge of normal +-n
    # iff signed measure nonzero
    ok2 = all(not signed_measure(e1, n).is_zero() for n in normals(e1))
    check(f'   [{name}] dX(n) != 0 for every actual outer normal n of X', ok2)
    return e1

F = Fr
sq = lambda x, y, s: [(F(x), F(y)), (F(x) + s, F(y)), (F(x) + s, F(y) + s), (F(x), F(y) + s)]

# ---------------- general additivity tests ----------------
# annulus cut into two C-shapes (union has a hole), plus the plug filling the hole
C1 = [(F(0), F(0)), (F(3), F(0)), (F(3), F(1)), (F(1), F(1)), (F(1), F(2)), (F(3), F(2)), (F(3), F(3)), (F(0), F(3))]
C2 = [(F(3), F(0)), (F(4), F(0)), (F(4), F(3)), (F(3), F(3)), (F(3), F(2)), (F(3), F(1))]
plug = [(F(1), F(1)), (F(3), F(1)), (F(3), F(2)), (F(1), F(2))]
test_additivity('annulus = two C-shapes (hole)', [C1, C2])
test_additivity('annulus + plug (hole filled)', [C1, C2, plug])
test_additivity('two squares touching at a vertex', [sq(0, 0, 1), sq(1, 1, 1)])
test_additivity('T-junction, partial shared edge', [sq(0, 0, 2), sq(2, 1, 2)])
test_additivity('side by side squares, collinear edges', [sq(0, 0, 1), sq(1, 0, 1), sq(5, 5, 1)])
test_additivity('hole touching outer boundary at a vertex',
                [[(F(0), F(0)), (F(4), F(0)), (F(4), F(4)), (F(2), F(2)), (F(1), F(3)), (F(2), F(4)), (F(0), F(4))],
                 [(F(4), F(4)), (F(2), F(4)), (F(3), F(3)), (F(2), F(2))]])
# control: with overlapping interiors additivity must fail
e2 = edges_additive([sq(0, 0, 2), sq(1, 1, 2)])
e1 = boundary_oracle([sq(0, 0, 2), sq(1, 1, 2)], Fr(1, 10**6))
bad = any(signed_measure(e1, n) != signed_measure(e2, n) for n in set(normals(e1)) | set(normals(e2)))
check('control: overlapping squares violate additivity', bad)

# ---------------- W = D1 u R D1 ----------------
def run_example(name, z, D1, kmax=8):
    R = make_R(z)
    Rinv = make_R(z, -1)
    D2 = [[R(v) for v in p] for p in D1]
    Wp = D1 + D2
    eW = test_additivity(f'{name}: W = D1 u RD1', Wp)
    eD1 = boundary_oracle(D1, Fr(1, 10**6))
    eD2 = boundary_oracle(D2, Fr(1, 10**6))
    # transformation rule: d(RX)(eps n) = R_* dX(n)
    ok = True
    for n in normals(eD1):
        en = primitive(cmul(EPS, n))
        ok &= signed_measure(eD2, en) == signed_measure(eD1, n).push(R)
    check(f'   [{name}] d(RX)(eps n) = R_* dX(n)', ok)
    alln = sorted(set(normals(eW)) | set(normals(eD1)) | set(normals(eD2)))
    # (i)
    ok = True
    for n in alln:
        lhs = signed_measure(eW, n)
        rhs = signed_measure(eD1, n) + signed_measure(eD1, primitive(cmul(cconj(EPS), n))).push(R)
        ok &= lhs == rhs
    check(f'   [{name}] (i) dW(n) = dD1(n) + R_* dD1(conj(eps) n), {len(alln)} directions', ok)
    # control: the wrong sign of the exponent must fail
    wrong = any(signed_measure(eW, n) != signed_measure(eD1, n) +
                signed_measure(eD1, primitive(cmul(EPS, n))).push(R) for n in alln)
    check(f'   [{name}] control: (i) with eps instead of conj(eps) fails', wrong)
    # orbits modulo +-1: the set of k with an edge of outer normal +-eps^k n
    def Iset(edges, n):
        s = set()
        nn = set(normals(edges))
        for k in range(-kmax, kmax + 1):
            nk = primitive(cmul(cpow(EPS, k), n))
            if nk in nn or (-nk[0], -nk[1]) in nn: s.add(k)
        return s
    def runs(I):
        out = []
        for k in sorted(I):
            if out and out[-1][1] == k - 1: out[-1][1] = k
            else: out.append([k, k])
        return out
    # (ii)  (7.5) on every maximal run [a, b] of I_1(n)
    ok = True; lengths = set(); nfail = 0; nruns = 0
    for n in normals(eD1):
        I1 = Iset(eD1, n)
        ok &= bool(I1) and max(abs(k) for k in I1) < kmax - 1
        for a, b in runs(I1):
            tot = Measure(); plain = Measure()
            for k in range(a, b + 2):
                nk = primitive(cmul(cpow(EPS, k), n))
                mk = signed_measure(eW, nk).push(make_R(z, -k))
                tot = tot + mk.times((-1) ** k)
                plain = plain + mk
            ok &= tot.is_zero()
            nfail += not plain.is_zero()
            nruns += 1
            lengths.add(b - a + 1)
    check(f'   [{name}] (ii) (7.5) on every maximal run of I_1(n)', ok,
          f'({nruns} runs, lengths {sorted(lengths)})')
    check(f'   [{name}] control: (7.5) without (-1)^k fails for some run', nfail > 0, f'({nfail} of {nruns})')
    # (iii) Proposition 7.5(2), at both ends of every maximal run of I_1(n)
    ok = True; info = []
    for n in sorted(set(normals(eW)) | set(normals(eD1))):
        K, K1 = Iset(eW, n), Iset(eD1, n)
        if not K or not K1: ok = False; continue
        ok &= (min(K) == min(K1) and max(K) == max(K1) + 1 and K <= (K1 | {k + 1 for k in K1}))
        for a, b in runs(K1):
            na = primitive(cmul(cpow(EPS, a), n)); nb = primitive(cmul(cpow(EPS, b + 1), n))
            ok &= a in K and b + 1 in K
            ok &= signed_measure(eW, na) == signed_measure(eD1, na)   # orbit a: exactly D1's edges
            ok &= signed_measure(eD2, na).is_zero()
            ok &= signed_measure(eW, nb) == signed_measure(eD2, nb)   # orbit b+1: exactly D2's edges
            ok &= signed_measure(eD1, nb).is_zero()
        info.append((sorted(K1), sorted(K)))
    check(f'   [{name}] (iii) min I = min I_1, max I = max I_1 + 1, end orbits from D1 / D2 only', ok)
    print('        (I_1, I) pairs:', sorted(set(map(str, info))))
    # (iv) circles about z
    import cmath, math
    zf = complex(float(z[0]), float(z[1]))
    polyf = [[complex(float(x), float(y)) for x, y in p] for p in Wp]
    def inside_f(pt):
        for p in polyf:
            c = False
            for i in range(len(p)):
                a, b = p[i], p[(i + 1) % len(p)]
                if (a.imag > pt.imag) != (b.imag > pt.imag):
                    if a.real + (pt.imag - a.imag) * (b.real - a.real) / (b.imag - a.imag) > pt.real: c = not c
            if c: return True
        return False
    full = 0
    for t in [0.05 * i for i in range(1, 200)]:
        if all(inside_f(zf + t * cmath.exp(1j * (2 * math.pi * j / 720 + 1e-3))) for j in range(720)): full += 1
    check(f'   [{name}] (iv) no sampled circle about z lies in W', full == 0)

z0 = (F(0), F(0))
R0 = make_R(z0)
p1, p2, q = (F(2), F(1, 2)), (F(4), F(-1, 3)), (F(9, 2), F(2))
sector = [z0, p1, p2, q, R0(p2), R0(p1)]
run_example('twisted sector', z0, [sector])

# general centre z, longer zigzag gamma, and a disconnected island
z1 = (F(1, 3), F(-2, 7))
R1 = make_R(z1)
g = [z1, add(z1, (F(1), F(1, 4))), add(z1, (F(2), F(-1, 5))), add(z1, (F(3), F(2, 5))), add(z1, (F(5), F(0)))]
outer = [add(z1, (F(6), F(2))), add(z1, (F(5), F(7, 2)))]
sector2 = g + outer + [R1(v) for v in g[:0:-1]]
island = [add(z1, (F(8), F(0))), add(z1, (F(9), F(0))), add(z1, (F(9), F(1)))]
run_example('zigzag sector + island, general z', z1, [sector2, island])

# D1 with a hole (as two pieces), whose rotated copy is disjoint; plus an island touching R(D1) at a vertex
ring_a = [add(z1, v) for v in C1]
ring_b = [add(z1, v) for v in C2]
shift = (F(10), F(0))
ring = [[add(v, shift) for v in ring_a], [add(v, shift) for v in ring_b]]
run_example('zigzag sector + far ring with hole', z1, [sector2] + ring)

# a parallelogram with outer normals +-(1,0) and +-eps^2 (1,0): I_1 = {0, 2}, two runs
par = [add(z1, v) for v in [(F(6), F(0)), (F(6) + 24 * F(1, 20), 7 * F(1, 20)),
                             (F(6) + 24 * F(1, 20), 7 * F(1, 20) + 1), (F(6), F(1))]]
run_example('parallelogram, I_1 with a gap', z1, [par])

# D1 and R D1 in contact: a square A, the preimage under R of a rectangle lying under A along part of
# its bottom edge, the preimage of a triangle touching the top edge of A at one vertex, and a far square
# with outer normals +-eps^2 (1,0), +-eps^2 (0,1).  For n = (1,0) and (0,1): I_1 = {-1, 0, 2}.
A = [(F(6), F(0)), (F(8), F(0)), (F(8), F(2)), (F(6), F(2))]
Rinv0 = make_R(z0, -1)
under = [(F(13, 2), F(-1)), (F(15, 2), F(-1)), (F(15, 2), F(0)), (F(13, 2), F(0))]
tri = [(F(7), F(2)), (F(15, 2), F(3)), (F(13, 2), F(3))]
e2v = cmul(cpow(EPS, 2), (F(1), F(0)))                 # eps^2
e2w = cmul(e2v, (F(0), F(1)))                          # i eps^2
c0 = (F(-8), F(2))
far = [c0, add(c0, scale(2, e2w)), add(add(c0, scale(2, e2w)), scale(-2, e2v)), add(c0, scale(-2, e2v))]
contact = [A, [Rinv0(v) for v in under], [Rinv0(v) for v in tri], far]
# the contact is as intended: R(D1) contains `under`, which shares the segment [13/2, 15/2] x {0} with A
eA = boundary_oracle([A], Fr(1, 10**6)); eU = boundary_oracle([under], Fr(1, 10**6))
on_axis = (signed_measure(eA, (0, 1)) + signed_measure(eU, (0, 1))).canon().get((0, 1, 0))
# on the line y = 0 the parameter is t = -x; what is left of the bottom edge of A is [6, 13/2] and [15/2, 8]
check('contact example: A and the rectangle under it share the segment [13/2, 15/2] x {0}',
      on_axis == ((F(-8), F(-15, 2), -1), (F(-13, 2), F(-6), -1)))
run_example('contact along part of an edge and at a vertex, I_1 with a gap', z0, contact)

print('failures:', fails)
sys.exit(1 if fails else 0)
