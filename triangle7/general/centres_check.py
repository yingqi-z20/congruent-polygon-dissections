#!/usr/bin/env python3
"""Checks for section 7.6 of README.md (Lemma 7.4, "three centres").

Lemma 7.4: if m_1 + m_2 + m_3 = 0, where m_k is a compactly supported signed
measure invariant under the rotation by 120 degrees about o_k and the three
centres are distinct, then every m_k vanishes.

1. The determinant in the proof.  With w = exp(2 pi i/3), <xi, x> = Re(conj(xi) x),
       Delta(xi) = det [ exp(-i <xi, conj(w)^j o_k>) ]   (j = 0,1,2; k = 1,2,3)
                 = S(A) - S(B),      S(y) = sum_j exp(-i <xi, w^j y>),
       A = o_1 + conj(w) o_2 + conj(w)^2 o_3,   B = o_1 + conj(w) o_3 + conj(w)^2 o_2,
       A - B = (conj(w) - conj(w)^2)(o_2 - o_3),  A - w B = (1 - w)(o_1 - o_3),
       A - w^2 B = (1 - conj(w))(o_1 - o_2).
   Delta is checked to be nonzero at random xi for distinct centres and to vanish
   identically when two centres coincide.

2. Four centres admit a relation (so "three" is sharp).  Expanding the 4 x 4
   determinant with a repeated row gives  sum_k (-1)^k e(o_k) M_k(xi) = 0, i.e.
       sum_k (-1)^k m_k = 0,
       m_k = sum_j delta(o_k + w^j A_k) - sum_j delta(o_k + w^j B_k),
   where A_k, B_k are formed from the three other centres in increasing order.
   The 24 signed points are checked to cancel exactly, each m_k is nonzero and
   invariant under the rotation about o_k.  Centres: random ones, and the
   configuration o_k = z + eps^k (o - z) of Proposition 7.5.

3. An exact discrete instance on the Eisenstein lattice Z[w].  For the rotation
   x -> w x + b (b in Z[w]) let V_b be the space of functions on the lattice
   points of a disc that are invariant under it (spanned by the orbits lying in
   the disc).  For three distinct b the sum V_b1 + V_b2 + V_b3 is direct (rank
   computed exactly over the rationals).  For four centres the number of
   relations is printed for information only: once the four dimensions add up
   to more than the number of points, counting alone forces relations, so this
   is not a test.  The test of the four-centre relation is part 2.

4. A formal example for the case o not on g_3(l) of Proposition 7.5.  With
   tau: x -> conj(x) + c, g3: x -> u x + t3, Theta: y -> uv conj(y) (origin o),
   R = Theta g3 tau g3^{-1} and the centres o_k = R^k(o), k = 0..3, the relation
   of part 2 is convolved with a family E_0 of three segments having dihedral
   symmetry of order 6 about the origin.  This gives tagged signed edge measures
   C_k = R^{-k} m_k and  B = B_1 + B_2 + B_3,  B_3 = C_3,  B_2 = C_2 - R C_3,
   B_1 = C_1 - R C_2 + R^2 C_3,  playing the role of the boundary of D_1.  Checked:
   C_0 - R C_1 + R^2 C_2 - R^3 C_3 = 0;  B is symmetric in the line g3(l);
   its signed edge lengths vanish;  B + R B is invariant under r and Theta and
   has normals in exactly four orbits eps^k mu_6 n.  In the notation of the
   proof of Proposition 7.5(3), C_k plays the role of Pi_{-k}(W) and the three
   brackets of B those of Pi_{-1}(D_1), Pi_{-2}(D_1), Pi_{-3}(D_1).  So the
   relations used in Proposition 7.5 are compatible with a chain of length
   four.  The example is not the boundary of a region: for every normal its
   first moment vanishes (hence all N_s vanish), while a region D has
   N_1(D) != 0.  Configurations in which two of the four centres are closer
   than 0.3, or in which eps^(6j) is within 0.05 of 1 for some j <= 12, are
   resampled, so that "nonzero" and the separation of the orbits can be tested
   with fixed thresholds.

Standard library only.  Exit status 0 if every check passes.
"""
import cmath, math, random, sys
from fractions import Fraction

W = cmath.exp(2j * math.pi / 3)
WB = W.conjugate()
fails = 0


def e(xi, y):
    return cmath.exp(-1j * (xi.conjugate() * y).real)


def S(xi, y):
    return sum(e(xi, W ** j * y) for j in range(3))


def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))


def AB(o1, o2, o3):
    return o1 + WB * o2 + WB ** 2 * o3, o1 + WB * o3 + WB ** 2 * o2


def rnd():
    return complex(random.uniform(-3, 3), random.uniform(-3, 3))


def report(name, err, tol=1e-9):
    global fails
    ok = err < tol
    fails += not ok
    print(f'{name:<58s} max error {err:.2e}{"" if ok else "   FAIL"}')


# ---------------- 1. the determinant of Lemma 7.4 ----------------
random.seed(20261231)
err_det = err_diff = err_coinc = 0.0
min_peak = float('inf')
for trial in range(200):
    o = [rnd() for _ in range(3)]
    A, B = AB(*o)
    err_diff = max(err_diff,
                   abs(A - B - (WB - WB ** 2) * (o[1] - o[2])),
                   abs(A - W * B - (1 - W) * (o[0] - o[2])),
                   abs(A - W ** 2 * B - (1 - WB) * (o[0] - o[1])))
    peak = 0.0
    for _ in range(20):
        xi = rnd()
        m = [[e(xi, WB ** j * o[k]) for k in range(3)] for j in range(3)]
        d = det3(m)
        err_det = max(err_det, abs(d - (S(xi, A) - S(xi, B))))
        peak = max(peak, abs(d))
    min_peak = min(min_peak, peak)
    # two coinciding centres: the determinant vanishes identically
    for a, b in ((0, 1), (0, 2), (1, 2)):
        oo = list(o)
        oo[b] = oo[a]
        for _ in range(5):
            xi = rnd()
            m = [[e(xi, WB ** j * oo[k]) for k in range(3)] for j in range(3)]
            err_coinc = max(err_coinc, abs(det3(m)))
report('1 Delta = S(A) - S(B)', err_det)
report('1 A - B, A - wB, A - w^2 B', err_diff)
report('1 Delta = 0 when two centres coincide', err_coinc)
ok = min_peak > 1e-3
fails += not ok
print(f'1 distinct centres: smallest max|Delta| over 200 triples   {min_peak:.3f}{"" if ok else "   FAIL"}')


# ---------------- 2. a relation with four centres ----------------
def four_relation(o):
    """Signed points of sum_k (-1)^k m_k; returns (residual, min size of m_k, symmetry error)."""
    total = {}
    min_mass = float('inf')
    sym_err = 0.0
    for k in range(4):
        a, b, c = [o[i] for i in range(4) if i != k]
        A, B = AB(a, b, c)
        pts = [(o[k] + W ** j * A, 1) for j in range(3)] + [(o[k] + W ** j * B, -1) for j in range(3)]
        mk = {}
        for x, sg in pts:
            key = (round(x.real, 7), round(x.imag, 7))
            mk[key] = mk.get(key, 0) + sg
            total[key] = total.get(key, 0) + (-1) ** k * sg
        min_mass = min(min_mass, sum(abs(v) for v in mk.values()))
        # invariance of m_k under the rotation about o_k
        for x, sg in pts:
            y = o[k] + W * (x - o[k])
            key = (round(y.real, 7), round(y.imag, 7))
            sym_err = max(sym_err, abs(mk.get(key, 0) - mk[(round(x.real, 7), round(x.imag, 7))]))
    return max(abs(v) for v in total.values()), min_mass, sym_err


res = mass = sym = 0.0
mass = float('inf')
for trial in range(200):
    if trial % 2:
        o = [rnd() for _ in range(4)]
    else:                       # the configuration of Proposition 7.5
        z, o0 = rnd(), rnd()
        eps = cmath.exp(1j * random.uniform(0.2, 2.9))
        o = [z + eps ** k * (o0 - z) for k in range(4)]
    r_, m_, s_ = four_relation(o)
    res, mass, sym = max(res, r_), min(mass, m_), max(sym, s_)
report('2 four centres: signed points cancel', res, 0.5)
report('2 each m_k invariant about o_k', sym, 0.5)
ok = mass == 6
fails += not ok
print(f'2 each m_k consists of 6 points of weight +-1               {"yes" if ok else "no   FAIL"}')


# ---------------- 3. exact discrete instance on Z[w] ----------------
# lattice point a + b w  <->  (a, b);  w (a + b w) = -b + (a - b) w
def rot(pt, b):
    a0, b0 = pt
    return (-b0 + b[0], a0 - b0 + b[1])


def norm2(pt):
    a0, b0 = pt
    return a0 * a0 - a0 * b0 + b0 * b0


def orbit_space(points, index, b):
    """Indicator vectors of the orbits of x -> w x + b that lie inside the point set."""
    seen, vecs = set(), []
    for pt in points:
        if pt in seen:
            continue
        orb = [pt, rot(pt, b), rot(rot(pt, b), b)]
        seen.update(orb)
        if all(q in index for q in orb):
            v = {}
            for q in set(orb):
                v[index[q]] = 1
            vecs.append(v)
    return vecs


def rank(vectors, n):
    """Exact rank over Q of sparse 0/1 vectors (fraction Gaussian elimination)."""
    pivots = {}                                  # leading index -> row (dict)
    r = 0
    for v in vectors:
        row = {i: Fraction(c) for i, c in v.items()}
        while row:
            lead = min(row)
            if lead not in pivots:
                pivots[lead] = row
                r += 1
                break
            p = pivots[lead]
            f = row[lead] / p[lead]
            for i, c in p.items():
                val = row.get(i, 0) - f * c
                if val == 0:
                    row.pop(i, None)
                else:
                    row[i] = val
    return r


def lattice_disc(radius2):
    R = int(math.isqrt(radius2)) + 2
    pts = [(a, b) for a in range(-2 * R, 2 * R + 1) for b in range(-2 * R, 2 * R + 1)
           if norm2((a, b)) <= radius2]
    return pts, {p: i for i, p in enumerate(pts)}


pts, index = lattice_disc(49)
random.seed(7)
direct_ok = True
tested = 0
for trial in range(12):
    bs = set()
    while len(bs) < 3:
        bs.add((random.randint(-3, 3), random.randint(-3, 3)))
    spaces = [orbit_space(pts, index, b) for b in bs]
    dims = [len(s) for s in spaces]
    rk = rank([v for s in spaces for v in s], len(pts))
    tested += 1
    if rk != sum(dims):
        direct_ok = False
        print('   not direct:', sorted(bs), dims, rk)
fails += not direct_ok
print(f'3 three centres on Z[w], {len(pts)} points, {tested} triples: sum direct   {"yes" if direct_ok else "no   FAIL"}')

# four centres at lattice points: b = (1 - w) c
def times_1_minus_w(c):
    a0, b0 = c                                   # (1 - w)(a + b w) = (a + b) + (2b - a) w
    return (a0 + b0, 2 * b0 - a0)


four = [times_1_minus_w(c) for c in ((0, 0), (1, 0), (0, 1), (2, 1))]
spaces = [orbit_space(pts, index, b) for b in four]
dims = [len(s) for s in spaces]
rk = rank([v for s in spaces for v in s], len(pts))
forced = max(0, sum(dims) - len(pts))
print(f'3 four centres on Z[w]: dims {dims}, rank {rk}, relations {sum(dims) - rk}'
      f' (counting alone forces {forced}; information only)')
for skip in range(4):
    sub = [s for i, s in enumerate(spaces) if i != skip]
    rk3 = rank([v for s in sub for v in s], len(pts))
    ok = rk3 == sum(len(s) for s in sub)
    fails += not ok
    print(f'  without centre {skip}: direct {"yes" if ok else "no   FAIL"}')



# ---------------- 4. a formal chain of length four ----------------
def canon(n):
    """Representative of the pair +-n, and the sign relating n to it."""
    if (n * cmath.exp(-0.7770123j)).real < 0:
        return -n, -1
    return n, 1


class Fam:
    """Formal family of tagged signed segments (weight, normal, endpoint, endpoint)."""

    def __init__(self, segs=None):
        self.s = list(segs or [])

    def __add__(self, other):
        return Fam(self.s + other.s)

    def __neg__(self):
        return Fam([(-w_, n, a, b) for (w_, n, a, b) in self.s])

    def __sub__(self, other):
        return self + (-other)

    def direct(self, lam, t):                    # x -> lam x + t
        return Fam([(w_, lam * n, lam * a + t, lam * b + t) for (w_, n, a, b) in self.s])

    def indirect(self, lam, t):                  # x -> lam conj(x) + t
        return Fam([(w_, lam * n.conjugate(), lam * a.conjugate() + t, lam * b.conjugate() + t)
                    for (w_, n, a, b) in self.s])

    def transform(self, xi):
        """Fourier transform at xi of the signed measure attached to each pair +-n."""
        d = {}
        for (w_, n, a, b) in self.s:
            rep, sg = canon(n)
            key = (round(rep.real, 6), round(rep.imag, 6))
            pa, pb = (xi.conjugate() * a).real, (xi.conjugate() * b).real
            if abs(pb - pa) < 1e-9:
                val = abs(b - a) * cmath.exp(-0.5j * (pa + pb))
            else:
                val = abs(b - a) * (cmath.exp(-1j * pb) - cmath.exp(-1j * pa)) / (-1j * (pb - pa))
            d[key] = d.get(key, 0) + sg * w_ * val
        return d

    def size(self, xis):
        return max((abs(val) for xi in xis for val in self.transform(xi).values()), default=0.0)

    def signed_lengths(self):
        d = {}
        for (w_, n, a, b) in self.s:
            rep, sg = canon(n)
            key = (round(rep.real, 6), round(rep.imag, 6))
            d[key] = d.get(key, 0) + sg * w_ * abs(b - a)
        return d


random.seed(5)
xis = [rnd() for _ in range(12)]
errs = {}
smallest = float('inf')
orbit_counts = set()


def note(name, val):
    errs[name] = max(errs.get(name, 0.0), val)


unmatched = 0
for trial in range(8):
    while True:
        u = cmath.exp(1j * random.uniform(0.3, 2.8))
        v = cmath.exp(1j * random.uniform(0.3, 2.8))
        eps = v / u
        t3 = complex(random.uniform(-1, 1), random.uniform(-1, 1))
        c = 1j * random.uniform(-1, 1)
        # centre z of R (origin at o) and distance of eps from the sixth roots of unity
        tR0 = u * v * (u * (-u.conjugate() * t3).conjugate() + u * c + t3).conjugate()
        # levels |k| <= 6 must be separated: eps^(6j) away from 1 for j <= 12
        if min(abs(eps ** (6 * j) - 1) for j in range(1, 13)) < 0.05:
            continue
        # the four centres R^k(o) must be well separated
        if min(abs(eps ** j - 1) for j in (1, 2, 3)) * abs(tR0 / (1 - eps)) < 0.3:
            continue
        break

    def tau(F):
        return F.indirect(1, c)

    def Theta(F):
        return F.indirect(u * v, 0)

    def g3(F):
        return F.direct(u, t3)

    def g3inv(F):
        return F.direct(u.conjugate(), -u.conjugate() * t3)

    def mu1(F):                                  # reflection in g3(l)
        return g3(tau(g3inv(F)))

    def rot(F):                                  # r
        return F.direct(W, 0)

    # R = Theta g3 tau g3^{-1}: x -> eps x + tR, with tR = R(0)
    tR = u * v * (u * (-u.conjugate() * t3).conjugate() + u * c + t3).conjugate()

    def R(F, k=1):
        lam, t = 1, 0
        step = (eps, tR) if k >= 0 else (eps.conjugate(), -eps.conjugate() * tR)
        for _ in range(abs(k)):
            lam, t = step[0] * lam, step[0] * t + step[1]
        return F.direct(lam, t)

    centres = [R(Fam([(1, 1, 0j, 0j)]), k).s[0][2] for k in range(4)]     # R^k(o), o = 0
    n0 = u * eps ** 2
    a1, a2, ell = random.uniform(0.2, 0.6), random.uniform(0.7, 1.2), random.uniform(0.3, 0.9)
    E0 = Fam()
    for j in range(3):
        lam = W ** j
        E0 = E0 + Fam([(1, lam * n0, lam * n0 * (a1 - 0.5j * ell), lam * n0 * (a1 + 0.5j * ell)),
                       (-1, lam * n0, lam * n0 * (a2 - 0.5j * ell), lam * n0 * (a2 + 0.5j * ell))])
    m = []
    for k in range(4):
        A, B = AB(*[centres[i] for i in range(4) if i != k])
        mk = Fam()
        for j in range(3):
            mk = mk + E0.direct(1, centres[k] + W ** j * A) - E0.direct(1, centres[k] + W ** j * B)
        m.append(mk)
    C = [R(m[k], -k) for k in range(4)]
    note('4 C_0 - R C_1 + R^2 C_2 - R^3 C_3 = 0', (C[0] - R(C[1]) + R(C[2], 2) - R(C[3], 3)).size(xis))
    for k in range(4):
        note('4 C_k invariant under r', (rot(C[k]) - C[k]).size(xis))
        note('4 Theta C_k = C_{3-k}', (Theta(C[k]) - C[3 - k]).size(xis))
    Bf = (C[1] - R(C[2]) + R(C[3], 2)) + (C[2] - R(C[3])) + C[3]
    Wf = Bf + R(Bf)
    note('4 B symmetric in g3(l)', (mu1(Bf) - Bf).size(xis))
    note('4 signed edge lengths of B', max(abs(x) for x in Bf.signed_lengths().values()))
    note('4 B + R B = C_0 + C_1 + C_2 + C_3', (Wf - (C[0] + C[1] + C[2] + C[3])).size(xis))
    note('4 B + R B invariant under r', (rot(Wf) - Wf).size(xis))
    note('4 B + R B invariant under Theta', (Theta(Wf) - Wf).size(xis))
    smallest = min(smallest, Bf.size(xis), min(Ck.size(xis) for Ck in C))
    # orbits eps^k mu_6 n0 met by the normals of B + R B
    levels = set()
    for key, val in Wf.transform(xis[0]).items():
        if abs(val) > 1e-9:
            n = complex(*key)
            hit = [k for k in range(-6, 7) if abs((n / (n0 * eps ** k)) ** 6 - 1) < 1e-5]
            unmatched += not hit
            levels.update(hit)
    orbit_counts.add(len(levels))
    # first moments of D = g3^{-1} B: for every normal separately (this gives
    # N_s = 0 for all s), and N_1 by level as a second computation
    D = g3inv(Bf)
    per_normal, coef = {}, {}
    for (w_, n, a, b) in D.s:
        rep_, sg = canon(n)
        key = (round(rep_.real, 6), round(rep_.imag, 6))
        mom = w_ * abs(b - a) * ((a + b) / 2).conjugate()
        per_normal[key] = per_normal.get(key, 0) + sg * mom
        lev = [k for k in range(-6, 7) if abs((n / eps ** k) ** 6 - 1) < 1e-5]
        if not lev:
            unmatched += 1
            continue
        coef[lev[0]] = coef.get(lev[0], 0) + n * mom
    note('4 first moment of the example, every normal', max(abs(x) for x in per_normal.values()))
    note('4 N_1 of the example, by level', max(abs(x) for x in coef.values()))

for name, val in errs.items():
    report(name, val)
ok = smallest > 1e-2 and orbit_counts == {4} and unmatched == 0
fails += not ok
print(f'4 example nonzero (smallest size {smallest:.3f}), orbits met: {sorted(orbit_counts)},'
      f' normals outside the chain: {unmatched}   {"" if ok else "FAIL"}')

print('failures:', fails)
sys.exit(1 if fails else 0)
