#!/usr/bin/env python3
"""Graded numerical check of README.md, sections 7.4 and 7.5.

It was written during an independent review of section 7 and complements
moment_check.py, which works with all classes merged.  Here unit vectors are
elements of Gamma = mu_12 x <b1> x <b2>, with exact class (a, b) in Z^2 and
torsion index k mod 12.  Laurent polynomials in C[Lambda] are dicts
{(a, b): complex}.  Coefficients are floating point, exponents are exact, so
the factors Z^[u] and the positions of the stars are really tested.

It checks
  1. the graded transformation rules of L_s, N_s, N'_s under direct and
     indirect motions, on random convex polygons;
  2. the values on the triangle T for nu = -i and nu = +i;
  3. the raw seven-piece expansions of N'_s and N_s (s = 1, 7, 13) and of
     N_s (s = 3, 9, 15) for the orientations (3.4) with arbitrary translations;
  4. on pieces built to satisfy Lemma 7.1, the forms used in Lemma 7.3:
     E_{s+1} (N'_s + N'_s^*) + C_s L_s and the sign of its starred relation,
     the N_s equation with its translation part (s = 1, 7, 13), and the left
     side of (7.2) (c1, c2 in the code are c_u, c_v of the text);
  5. the elementary identities on the motions used in Theorem 4.
It is a numerical illustration, not part of any proof.

usage: graded_check.py        (prints five maximal errors, all below 1e-11)
"""
import cmath, math, random, sys

random.seed(20261231)
NT = 12
zeta = cmath.exp(2j * cmath.pi / NT)
B1 = cmath.exp(1j * 0.6180339887)      # "generic" unit vectors (free generators)
B2 = cmath.exp(1j * 1.4142135623)
w = cmath.exp(2j * cmath.pi / 3)

class G:                                # element of Gamma
    __slots__ = ('k', 'a', 'b')
    def __init__(s, k=0, a=0, b=0): s.k, s.a, s.b = k % NT, a, b
    def val(s): return zeta ** s.k * B1 ** s.a * B2 ** s.b
    def cls(s): return (s.a, s.b)
    def __mul__(s, o): return G(s.k + o.k, s.a + o.a, s.b + o.b)
    def inv(s): return G(-s.k, -s.a, -s.b)          # = complex conjugate
    def neg(s): return G(s.k + NT // 2, s.a, s.b)

ONE = G(); OMEGA = G(4); MINUS_I = G(9); PLUS_I = G(3)
assert abs(OMEGA.val() - w) < 1e-12 and abs(MINUS_I.val() + 1j) < 1e-12

# ---------- Laurent polynomials ----------
def padd(*ps):
    r = {}
    for p in ps:
        for e, c in p.items(): r[e] = r.get(e, 0) + c
    return r
def pscale(c, p): return {e: c * v for e, v in p.items()}
def pmul(p, q):
    r = {}
    for e, c in p.items():
        for f, d in q.items():
            g = (e[0] + f[0], e[1] + f[1]); r[g] = r.get(g, 0) + c * d
    return r
def pstar(p): return {(-e[0], -e[1]): c.conjugate() if isinstance(c, complex) else c for e, c in p.items()}
def mono(c, e): return {tuple(e): c}
def pnorm(p): return max([abs(c) for c in p.values()] + [0.0])
def pdiff(p, q): return pnorm(padd(p, pscale(-1, q)))

# ---------- polygons as edge lists (normal in Gamma, endpoints a, b) ----------
def convex_from_edges(normals_lengths, shift=0j):
    """edges given by (G normal, length), sum l*n = 0; returns list of (n, a, b)."""
    es = sorted(normals_lengths, key=lambda nl: cmath.phase(nl[0].val()))
    tot = sum(l * n.val() for n, l in es)
    assert abs(tot) < 1e-9, tot
    pts = [shift]; out = []
    for n, l in es:
        t = 1j * n.val()               # counterclockwise tangent
        a = pts[-1]; b = a + l * t
        out.append((n, a, b)); pts.append(b)
    assert abs(pts[-1] - pts[0]) < 1e-9
    return out

def random_closed(m=7):
    while True:
        ns = [G(random.randrange(NT), random.randint(-2, 2), random.randint(-2, 2)) for _ in range(m)]
        ls = [random.uniform(0.3, 1.5) for _ in range(m - 2)]
        s = sum(l * n.val() for n, l in zip(ns, ls))
        n1, n2 = ns[-2].val(), ns[-1].val()
        det = (n1.conjugate() * n2).imag
        if abs(det) < 0.2: continue
        # solve x*n1 + y*n2 = -s
        x = ((-s).conjugate() * n2).imag / (n1.conjugate() * n2).imag
        y = ((-s).conjugate() * n1).imag / (n2.conjugate() * n1).imag
        if x > 0.2 and y > 0.2:
            return convex_from_edges(list(zip(ns, ls + [x, y])), shift=complex(random.uniform(-1, 1), random.uniform(-1, 1)))

def Ls(Q, s):
    r = {}
    for n, a, b in Q:
        r[n.cls()] = r.get(n.cls(), 0) + abs(b - a) * n.val() ** s
    return r
def Ns(Q, s):       # sum n^s Z^[n] int conj(x) ds
    r = {}
    for n, a, b in Q:
        r[n.cls()] = r.get(n.cls(), 0) + abs(b - a) * ((a + b) / 2).conjugate() * n.val() ** s
    return r
def Nps(Q, s):      # sum n^s Z^[n] int x ds
    r = {}
    for n, a, b in Q:
        r[n.cls()] = r.get(n.cls(), 0) + abs(b - a) * ((a + b) / 2) * n.val() ** s
    return r

def direct(Q, u, t):
    return [(u * n, u.val() * a + t, u.val() * b + t) for n, a, b in Q]
def indirect(Q, u, t):
    return [(u * n.inv(), u.val() * a.conjugate() + t, u.val() * b.conjugate() + t) for n, a, b in Q]

def check_normals(Q):
    """the stored Gamma normal really is the outward normal of the (convex or mirrored) polygon"""
    cen = sum((a + b) / 2 for _, a, b in Q) / len(Q)
    for n, a, b in Q:
        t = (b - a) / abs(b - a)
        assert abs((n.val().conjugate() * t).real) < 1e-9          # perpendicular
        assert (n.val().conjugate() * ((a + b) / 2 - cen)).real > 0  # outward (convex)

worst = 0.0
def upd(x):
    global worst
    worst = max(worst, x)

# ---------- 1. graded transformation rules ----------
for trial in range(30):
    Q = random_closed(); check_normals(Q)
    u = G(random.randrange(NT), random.randint(-2, 2), random.randint(-2, 2))
    t = complex(random.uniform(-2, 2), random.uniform(-2, 2))
    Zu = mono(1, u.cls()); uv = u.val()
    D = direct(Q, u, t); I = indirect(Q, u, t)
    check_normals(D); check_normals(I)
    for s in (1, 3, 5, 7, 9, 15, -3):
        L, N, Np = Ls(Q, s), Ns(Q, s), Nps(Q, s)
        upd(pdiff(Ls(D, s), pmul(Zu, pscale(uv ** s, L))))
        upd(pdiff(Ls(I, s), pmul(Zu, pscale(uv ** s, pstar(L)))))
        upd(pdiff(Ns(D, s), pmul(Zu, padd(pscale(uv ** (s - 1), N), pscale(uv ** s * t.conjugate(), L)))))
        upd(pdiff(Nps(D, s), pmul(Zu, padd(pscale(uv ** (s + 1), Np), pscale(uv ** s * t, L)))))
        upd(pdiff(Ns(I, s), pmul(Zu, padd(pscale(uv ** (s - 1), pstar(N)), pscale(uv ** s * t.conjugate(), pstar(L))))))
        upd(pdiff(Nps(I, s), pmul(Zu, padd(pscale(uv ** (s + 1), pstar(Np)), pscale(uv ** s * t, pstar(L))))))
print('1. graded transformation rules (direct/indirect, L_s, N_s, N\'_s): max error %.2e' % worst)

# ---------- 2. values on T (graded; all three normals in class 0) ----------
worst = 0.0
for nu in (MINUS_I, PLUS_I):
    a = 1.9; o = 0.37 - 0.52j
    T = convex_from_edges([(nu, a), (nu * OMEGA, a), (nu * OMEGA * OMEGA, a)])
    cen = sum(x for _, x, _ in T) / 3
    T = [(n, x - cen + o, y - cen + o) for n, x, y in T]
    area = math.sqrt(3) / 4 * a * a
    upd(pdiff(Nps(T, 1), {}))
    upd(pdiff(Ns(T, 1), mono(2 * area, (0, 0))))
    for s in (3, 9, 15, 21):
        upd(pdiff(Ls(T, s), mono(3 * a * nu.val() ** s, (0, 0))))
        upd(pdiff(Ns(T, s), mono(3 * a * nu.val() ** s * o.conjugate(), (0, 0))))
        assert abs(nu.val() ** s - (1j if (nu.val() ** s).imag > 0 else -1j)) < 1e-12   # purely imaginary
    for s in (1, 5, 7, 11):
        upd(pdiff(Ls(T, s), {}))
    for s in (1, 7, 13, 19):
        upd(pdiff(Nps(T, s), {}))
        upd(pdiff(Ns(T, s), mono(2 * area * nu.val() ** (s - 1), (0, 0))))
print('2. N\'_s(T)=0, N_s(T)=2|T| nu^(s-1) (s=1 mod 6), L_s(T)=3a nu^s, N_s(T)=3a nu^s conj(o) (3|s): max error %.2e' % worst)

# ---------- 3. seven-piece sums, raw expansion (arbitrary P, arbitrary translations) ----------
worst = 0.0
def seven(P, u, v, ts):
    t1, t2, t3, t4, t5, t6 = ts
    return [P, direct(P, OMEGA, t1), direct(P, OMEGA * OMEGA, t2), direct(P, u, t3), direct(P, v, t4),
            indirect(P, u, t5), indirect(P, v, t6)]
def E(k, u, v):
    return padd(mono(u.val() ** k, u.cls()), mono(v.val() ** k, v.cls()))
for trial in range(20):
    P = random_closed()
    u = G(random.randrange(0, NT, 4), *random.choice([(1, 0), (2, 1), (1, 1), (0, 1), (1, -1)]))
    v = G(random.randrange(0, NT, 4), *random.choice([(0, 1), (2, 0), (-1, 0), (1, 0), (2, 2)]))
    ts = [complex(random.uniform(-2, 2), random.uniform(-2, 2)) for _ in range(6)]
    t1, t2, t3, t4, t5, t6 = ts
    pcs = seven(P, u, v, ts)
    p, q = u.cls(), v.cls(); uv_, vv_ = u.val(), v.val()
    # N'_s and N_s, s = 1 mod 6
    g0 = w * t1 + w * w * t2
    for s in (1, 7, 13):
        L, Np, N = Ls(P, s), Nps(P, s), Ns(P, s)
        lhs = padd(*[Nps(X, s) for X in pcs])
        rhs = padd(pscale(g0, L), pmul(E(s + 1, u, v), padd(Np, pstar(Np))),
                   pmul(padd(mono(uv_ ** s * t3, p), mono(vv_ ** s * t4, q)), L),
                   pmul(padd(mono(uv_ ** s * t5, p), mono(vv_ ** s * t6, q)), pstar(L)))
        upd(pdiff(lhs, rhs))
        lhs = padd(*[Ns(X, s) for X in pcs])
        rhs = padd(pscale(3, N), pmul(E(s - 1, u, v), padd(N, pstar(N))),
                   pscale(w * t1.conjugate() + w * w * t2.conjugate(), L),
                   pmul(padd(mono(uv_ ** s * t3.conjugate(), p), mono(vv_ ** s * t4.conjugate(), q)), L),
                   pmul(padd(mono(uv_ ** s * t5.conjugate(), p), mono(vv_ ** s * t6.conjugate(), q)), pstar(L)))
        upd(pdiff(lhs, rhs))
    L, Np = Ls(P, 1), Nps(P, 1)
    # N_s, s = 3 mod 6
    for s in (3, 9, 15):
        Lq, N = Ls(P, s), Ns(P, s)
        lhs = padd(*[Ns(X, s) for X in pcs])
        rhs = padd(pscale(t1.conjugate() + t2.conjugate(), Lq), pmul(E(s - 1, u, v), padd(N, pstar(N))),
                   pmul(padd(mono(uv_ ** s * t3.conjugate(), p), mono(vv_ ** s * t4.conjugate(), q)), Lq),
                   pmul(padd(mono(uv_ ** s * t5.conjugate(), p), mono(vv_ ** s * t6.conjugate(), q)), pstar(Lq)))
        upd(pdiff(lhs, rhs))
    # N_1 (used in Lemma 7.3(1) and the last remark)
    N = Ns(P, 1)
    lhs = padd(*[Ns(X, 1) for X in pcs])
    Wp = padd(mono(1, p), mono(1, q))
    rhs = padd(pscale(3, N), pmul(Wp, padd(N, pstar(N))),
               pscale(w * t1.conjugate() + w * w * t2.conjugate(), L),
               pmul(padd(mono(uv_ * t3.conjugate(), p), mono(vv_ * t4.conjugate(), q)), L),
               pmul(padd(mono(uv_ * t5.conjugate(), p), mono(vv_ * t6.conjugate(), q)), pstar(L)))
    upd(pdiff(lhs, rhs))
print('3. raw seven-piece expansions of N\'_s, N_s (s=1,7,13) and N_s (s=3,9,15): max error %.2e' % worst)

# ---------- 4. pieces satisfying Lemma 7.1: final forms used in Lemma 7.3 ----------
def lemma71_piece():
    """convex polygon with normals  -i (length a)  and  {m, -w m, -conj m, conj(w m)} (length l_m):
    then d_P(conj n) = -d_P(n) and the w-orbit sums of d_P equal those of T (edge a, nu = -i)."""
    while True:
        es = []; a = 0.0
        for _ in range(random.randint(1, 3)):
            m = G(random.randrange(NT), random.randint(-2, 2), random.randint(-2, 2))
            l = random.uniform(0.3, 1.2)
            quad = [m, (OMEGA * m).neg(), m.inv().neg(), (OMEGA * m).inv()]
            es += [(n, l) for n in quad]
            a += 2 * l * (m.val().imag - (w * m.val()).imag)
        if a > 0.3:
            es.append((MINUS_I, a))
            return convex_from_edges(es, shift=complex(random.uniform(-1, 1), random.uniform(-1, 1))), a
worst = 0.0
for trial in range(20):
    P, a = lemma71_piece(); check_normals(P)
    nu = -1j
    for s in (1, 5, 7, 11, 13):
        L = Ls(P, s); upd(pdiff(pstar(L), pscale(-1, L)))            # L_s^* = -L_s
    for s in (3, 9, 15):
        upd(pdiff(Ls(P, s), mono(a * nu ** s, (0, 0))))               # L_s(P) = a nu^s
    u = G(random.randrange(0, NT, 4), *random.choice([(1, 0), (2, 1), (1, 1), (1, -1)]))
    v = G(random.randrange(0, NT, 4), *random.choice([(0, 1), (2, 0), (-1, 0), (2, 2), (-1, 1)]))
    ts = [complex(random.uniform(-2, 2), random.uniform(-2, 2)) for _ in range(6)]
    t1, t2, t3, t4, t5, t6 = ts
    pcs = seven(P, u, v, ts)
    p, q = u.cls(), v.cls(); uv_, vv_ = u.val(), v.val()
    c1 = uv_ * (t3 - t5).conjugate(); c2 = vv_ * (t4 - t6).conjugate(); g0 = w * t1 + w * w * t2
    for s in (1, 7, 13):
        L, Np = Ls(P, s), Nps(P, s)
        C = padd(mono(g0, (0, 0)), mono(uv_ ** (s + 1) * c1.conjugate(), p), mono(vv_ ** (s + 1) * c2.conjugate(), q))
        lhs = padd(*[Nps(X, s) for X in pcs])
        rhs = padd(pmul(E(s + 1, u, v), padd(Np, pstar(Np))), pmul(C, L))
        upd(pdiff(lhs, rhs))                                          # E_{s+1}(N'_s+N'_s^*) + C_s L_s
        # the starred relation, with the sign claimed in the text
        upd(pdiff(pstar(rhs), padd(pmul(pstar(E(s + 1, u, v)), padd(Np, pstar(Np))), pscale(-1, pmul(pstar(C), L)))))
        # N_s equation: 3 N_s + E_{s-1}(N_s+N_s^*) + (w conj t1 + w^2 conj t2 + c1 u^{s-1} Z^p + c2 v^{s-1} Z^q) L_s
        N = Ns(P, s)
        lhs = padd(*[Ns(X, s) for X in pcs])
        rhs = padd(pscale(3, N), pmul(E(s - 1, u, v), padd(N, pstar(N))),
                   pmul(padd(mono(w * t1.conjugate() + w * w * t2.conjugate(), (0, 0)),
                             mono(c1 * uv_ ** (s - 1), p), mono(c2 * vv_ ** (s - 1), q)), L))
        upd(pdiff(lhs, rhs))
    L, Np = Ls(P, 1), Nps(P, 1)
    for s in (3, 9, 15):
        N = Ns(P, s)
        lhs = padd(*[Ns(X, s) for X in pcs])
        rhs = padd(pmul(E(s - 1, u, v), padd(N, pstar(N))),
                   mono(a * nu ** s * (t1 + t2).conjugate(), (0, 0)),
                   mono(a * nu ** s * c1 * uv_ ** (s - 1), p), mono(a * nu ** s * c2 * vv_ ** (s - 1), q))
        upd(pdiff(lhs, rhs))                                          # => (7.2) once lhs = 3 a nu^s conj(o)
    # N_1 equation: translation part is (w conj t1 + w^2 conj t2 + c1 Z^p + c2 Z^q) L
    N = Ns(P, 1)
    lhs = padd(*[Ns(X, 1) for X in pcs])
    Wp = padd(mono(1, p), mono(1, q))
    rhs = padd(pscale(3, N), pmul(Wp, padd(N, pstar(N))),
               pmul(padd(mono(w * t1.conjugate() + w * w * t2.conjugate(), (0, 0)), mono(c1, p), mono(c2, q)), L))
    upd(pdiff(lhs, rhs))
print('4. Lemma-7.1-type pieces: L_s^*=-L_s, L_s=a nu^s, E_{s+1}(N\'_s+N\'_s^*)+C_s L_s, starred sign, N_s form (s=1,7,13), (7.2) form: max error %.2e' % worst)

# ---------- 5. elementary identities about the motions ----------
worst = 0.0
for trial in range(200):
    u = cmath.exp(1j * random.uniform(0, 7)); v = cmath.exp(1j * random.uniform(0, 7))
    t = [complex(random.uniform(-2, 2), random.uniform(-2, 2)) for _ in range(7)]
    o = complex(random.uniform(-2, 2), random.uniform(-2, 2))
    x = complex(random.uniform(-2, 2), random.uniform(-2, 2))
    g3 = lambda y: u * y + t[3]; g5 = lambda y: u * y.conjugate() + t[5]
    g5inv = lambda y: (u.conjugate() * (y - t[5])).conjugate()
    c1 = u * (t[3] - t[5]).conjugate()
    upd(abs(g5inv(g3(x)) - (x.conjugate() + c1)))
    upd(abs(u * (t[3] - t[5]) - u * u * c1.conjugate()))
    # gamma_0 = 0 and t1 + t2 = 3 o  <=>  t1 = (1-w) o, t2 = (1-w^2) o
    t1 = (1 - w) * o; t2 = (1 - w * w) * o
    upd(abs(w * t1 + w * w * t2)); upd(abs(t1 + t2 - 3 * o))
    g0 = complex(random.uniform(-1, 1), random.uniform(-1, 1)); sm = complex(random.uniform(-1, 1), random.uniform(-1, 1))
    # solve w T1 + w^2 T2 = g0, T1 + T2 = sm  (unique solution; determinant w - w^2 != 0)
    T2 = (g0 - w * sm) / (w * w - w); T1 = sm - T2
    upd(abs(w * T1 + w * w * T2 - g0))
    # x -> conj(x) + i c is the reflection in Im x = c/2
    c = random.uniform(-3, 3); y = x.conjugate() + 1j * c
    upd(abs(y.real - x.real)); upd(abs((y.imag + x.imag) / 2 - c / 2))
    # Theta = g4 tau g3^{-1} has linear part u v conj
    tau = lambda y: y.conjugate() + 1j * c
    g4 = lambda y: v * y + t[4]; g3inv = lambda y: u.conjugate() * (y - t[3])
    Th = lambda y: g4(tau(g3inv(y)))
    upd(abs((Th(x) - Th(0)) - u * v * x.conjugate()))
    # two rotations by +120 about A and -120 about B compose to translation by (1-w)(A-B)
    A = complex(random.uniform(-1, 1), random.uniform(-1, 1)); B = complex(random.uniform(-1, 1), random.uniform(-1, 1))
    R1 = lambda y: w * (y - A) + A; R2 = lambda y: w.conjugate() * (y - B) + B
    upd(abs(R1(R2(x)) - x - (1 - w) * (A - B)))
print('5. g5^-1 g3, u(t3-t5)=u^2 conj c1, (gamma_0, t1+t2) <-> (g1,g2)=(r,r^2), reflection axis, lin(Theta), rotation composite: max error %.2e' % worst)
