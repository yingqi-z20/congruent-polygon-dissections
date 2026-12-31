#!/usr/bin/env python3
"""Numerical check of section 7.4 of README.md for all the cases admitted by
Theorem 4, including those where u or v is a root of unity.

It was written for the second independent re-check of section 7 and
complements graded_check.py, in which u and v always have a nonzero class.
Directions are elements of Gamma = mu_1260 x Z^2 with an exact label; the value
is exp(2 pi i k/1260) * exp(i a) * exp(i (sqrt3-1) b).  Polygons carry float
vertices and exact labels; after every motion the label is compared with the
outward normal recomputed from the vertices and the orientation.

It checks
  1. the values of L_s, N_s, N'_s on the triangle T for all odd s from -11 to
     33, both signs of nu, and the two displayed formulas of section 7.4;
  2. in 17 configurations of (u, v) -- generic, q = 0 with v of order 1, 3, 5,
     9, p = 0 with u of order 5, 7, q = -p with uv of order 1, 3, 5, 7, 9,
     q = 2p, q = -2p, q = p with u/v of order 1, 3, 5 -- the raw seven-piece
     expansions of L_s, N_s, N'_s for every odd s from -7 to 25, and, on
     pieces built to satisfy Lemma 7.1, the reduced forms used in the proof of
     Lemma 7.3 together with the two eliminations.
It is a numerical illustration, not part of any proof.

usage: expansion_check.py     (prints maximal errors; exit status 0 if all are below 1e-9)
"""
import cmath, math, random, sys
random.seed(987654321)
NT = 1260
TH1, TH2 = 1.0, math.sqrt(3) - 1
W = cmath.exp(2j * math.pi / 3)

def val(g):
    return cmath.exp(2j * math.pi * g[0] / NT + 1j * (TH1 * g[1] + TH2 * g[2]))
def mul(g, h): return ((g[0] + h[0]) % NT, g[1] + h[1], g[2] + h[2])
def inv(g): return ((-g[0]) % NT, -g[1], -g[2])
def neg(g): return ((g[0] + NT // 2) % NT, g[1], g[2])
def cls(g): return (g[1], g[2])
def root(order, j=1):
    assert NT % order == 0
    return ((NT // order * j) % NT, 0, 0)
ONE = (0, 0, 0); OM = root(3); OM2 = root(3, 2); PI_ = root(4); MI_ = root(4, 3)
assert abs(val(OM) - W) < 1e-14 and abs(val(PI_) - 1j) < 1e-14 and abs(val(MI_) + 1j) < 1e-14

# ---- Laurent polynomials: dict exponent -> complex
def padd(*ps):
    r = {}
    for p in ps:
        for e, c in p.items(): r[e] = r.get(e, 0) + c
    return r
def psc(c, p): return {e: c * x for e, x in p.items()}
def pmul(p, q):
    r = {}
    for e, c in p.items():
        for f, d in q.items():
            g = (e[0] + f[0], e[1] + f[1]); r[g] = r.get(g, 0) + c * d
    return r
def pstar(p): return {(-e[0], -e[1]): complex(c).conjugate() for e, c in p.items()}
def mono(c, e): return {tuple(e): c}
def pnorm(p): return max([abs(c) for c in p.values()] + [0.0])
def pdiff(p, q): return pnorm(padd(p, psc(-1, q)))
Z0 = (0, 0)

# ---- polygons
def convex(nl, shift=0j):
    es = sorted(nl, key=lambda x: cmath.phase(val(x[0])))
    assert abs(sum(l * val(n) for n, l in es)) < 1e-9
    pts = [shift]; out = []
    for n, l in es:
        a = pts[-1]; b = a + l * 1j * val(n)
        out.append((n, a, b)); pts.append(b)
    assert abs(pts[-1] - pts[0]) < 1e-9
    return out

def geom_check(Q):
    """closed chain; label value == outward normal from vertices and orientation"""
    for i in range(len(Q)):
        assert abs(Q[i][2] - Q[(i + 1) % len(Q)][1]) < 1e-9
    area2 = sum((a.conjugate() * b).imag for _, a, b in Q)
    sgn = 1 if area2 > 0 else -1
    for n, a, b in Q:
        t = (b - a) / abs(b - a)
        assert abs(val(n) - (-1j * t * sgn)) < 1e-9, (val(n), -1j * t * sgn)

def direct(Q, U, t):
    u = val(U); R = [(mul(U, n), u * a + t, u * b + t) for n, a, b in Q]
    geom_check(R); return R
def indirect(Q, U, t):
    u = val(U); R = [(mul(U, inv(n)), u * a.conjugate() + t, u * b.conjugate() + t) for n, a, b in Q]
    geom_check(R); return R

def Ls(Q, s):
    r = {}
    for n, a, b in Q: r[cls(n)] = r.get(cls(n), 0) + abs(b - a) * val(n) ** s
    return r
def Ns(Q, s):
    r = {}
    for n, a, b in Q: r[cls(n)] = r.get(cls(n), 0) + abs(b - a) * ((a + b) / 2).conjugate() * val(n) ** s
    return r
def Nps(Q, s):
    r = {}
    for n, a, b in Q: r[cls(n)] = r.get(cls(n), 0) + abs(b - a) * ((a + b) / 2) * val(n) ** s
    return r

def random_convex(m=7, tors_step=1):
    while True:
        ns = [((random.randrange(0, NT, tors_step)), random.randint(-2, 2), random.randint(-2, 2)) for _ in range(m)]
        vals = [val(n) for n in ns]
        if min(abs(vals[i] - vals[j]) for i in range(m) for j in range(i)) < 1e-3: continue
        ls = [random.uniform(0.3, 1.5) for _ in range(m - 2)]
        s = sum(l * x for x, l in zip(vals, ls))
        n1, n2 = vals[-2], vals[-1]
        det = (n1.conjugate() * n2).imag
        if abs(det) < 0.2: continue
        x = ((-s).conjugate() * n2).imag / det          # x n1 + y n2 = -s
        y = ((-s).conjugate() * n1).imag / (-det)
        if x > 0.2 and y > 0.2:
            assert abs(x * n1 + y * n2 + s) < 1e-9
            Q = convex(list(zip(ns, ls + [x, y])), shift=complex(random.uniform(-1, 1), random.uniform(-1, 1)))
            geom_check(Q); return Q

worst = {}
def upd(key, x): worst[key] = max(worst.get(key, 0.0), x)

# ================= item 1: values on T, all odd s, both nu =================
for NU in (MI_, PI_):
    nu = val(NU)
    for trial in range(5):
        a = random.uniform(0.5, 3); o = complex(random.uniform(-2, 2), random.uniform(-2, 2))
        T = convex([(NU, a), (mul(NU, OM), a), (mul(NU, OM2), a)])
        cen = sum(x for _, x, _ in T) / 3
        T = [(n, x - cen + o, y - cen + o) for n, x, y in T]
        geom_check(T)
        rho = a / (2 * math.sqrt(3)); area = math.sqrt(3) / 4 * a * a
        for n, x, y in T:                                   # midpoints o + rho * normal
            assert abs((x + y) / 2 - (o + rho * val(n))) < 1e-12
            assert cls(n) == Z0
        assert abs(3 * a * rho - 2 * area) < 1e-12
        for s in range(-11, 35, 2):
            Lt, Nt, Npt = Ls(T, s), Ns(T, s), Nps(T, s)
            if s % 3 == 0:
                eL, eN, eNp = 3 * a * nu ** s, 3 * a * nu ** s * o.conjugate(), 3 * a * nu ** s * o
            elif s % 3 == 1:
                eL, eN, eNp = 0, 2 * area * nu ** (s - 1), 0
                assert abs((nu ** (s - 1)).imag) < 1e-12 and abs(abs(nu ** (s - 1)) - 1) < 1e-12   # real, +-1
                assert abs(nu ** (s - 1) - (-1) ** ((s - 1) // 6)) < 1e-12
            else:
                eL, eN, eNp = 0, 0, 2 * area * nu ** (s + 1)
            upd('1 T values', max(pdiff(Lt, mono(eL, Z0)), pdiff(Nt, mono(eN, Z0)), pdiff(Npt, mono(eNp, Z0))))
            # the displayed formulas of 7.4
            f1 = a * nu ** s * sum(W ** (k * s) * (o.conjugate() + rho * nu.conjugate() * W ** (-k)) for k in range(3))
            f2 = a * nu ** s * sum(W ** (k * s) * (o + rho * nu * W ** k) for k in range(3))
            upd('1 T displayed', max(pdiff(Nt, mono(f1, Z0)), pdiff(Npt, mono(f2, Z0))))

# ================= item 2: seven-piece expansions =================
def E(k, U, V): return padd(mono(val(U) ** k, cls(U)), mono(val(V) ** k, cls(V)))
def seven(P, U, V, ts):
    t1, t2, t3, t4, t5, t6 = ts
    return [P, direct(P, OM, t1), direct(P, OM2, t2), direct(P, U, t3), direct(P, V, t4),
            indirect(P, U, t5), indirect(P, V, t6)]

def odd(k): return (4 * k) % NT            # torsion index of an odd-order root (order | 315)
configs = []
def add(name, U, V): configs.append((name, U, V))
add('generic rank 2', (odd(7), 1, 0), (odd(35), 0, 1))
add('q=0, v order 5', (odd(3), 1, 0), root(5, 2))
add('q=0, v order 9', (odd(11), 1, 1), root(9, 4))
add('q=0, v order 3', (odd(1), 1, 0), root(3))
add('q=0, v=1', (odd(1), 2, 1), ONE)
add('p=0, u order 5', root(5), (odd(9), 0, 1))
add('p=0, u order 7', root(7, 3), (odd(9), 1, -1))
for od, j in ((1, 0), (3, 1), (5, 2), (7, 3), (9, 2)):
    U = (odd(13), 1, 1); R = root(od, j) if od > 1 else ONE
    V = mul(R, inv(U))
    add('q=-p, uv order %d' % od, U, V)
add('q=2p', (odd(2), 1, 0), (odd(5), 2, 0))
add('q=-2p', (odd(2), 1, 0), (odd(5), -2, 0))
for od, j in ((1, 0), (3, 2), (5, 1)):
    U = (odd(13), 1, -1); R = root(od, j) if od > 1 else ONE
    add('q=p, u/v order %d' % od, U, mul(R, U))

def lemma71_piece():
    """convex polygon with d(conj n) = -d(n) and omega-orbit sums of d equal to those of T (side a, normal NU)"""
    while True:
        es = []; im = 0.0
        for _ in range(random.randint(1, 3)):
            m = (random.randrange(NT), random.randint(-2, 2), random.randint(-2, 2))
            l = random.uniform(0.3, 1.2)
            quad = [m, neg(mul(OM, m)), neg(inv(m)), inv(mul(OM, m))]
            es += [(n, l) for n in quad]
            im += 2 * l * (val(m) * (1 - W)).imag
        vals = [val(n) for n, _ in es]
        if min(abs(vals[i] - vals[j]) for i in range(len(vals)) for j in range(i)) < 1e-3: continue
        if abs(im) < 0.3: continue
        NU = MI_ if im > 0 else PI_; a = abs(im)
        if min(abs(val(NU) - x) for x in vals) < 1e-3: continue
        Q = convex(es + [(NU, a)], shift=complex(random.uniform(-1, 1), random.uniform(-1, 1)))
        geom_check(Q); return Q, a, NU

SODD = list(range(-7, 27, 2))
for name, U, V in configs:
    u, v = val(U), val(V); p, q = cls(U), cls(V)
    for trial in range(4):
        # ---- raw expansions, arbitrary polygon, every odd s
        P = random_convex()
        ts = [complex(random.uniform(-2, 2), random.uniform(-2, 2)) for _ in range(6)]
        t1, t2, t3, t4, t5, t6 = ts
        pcs = seven(P, U, V, ts)
        for s in SODD:
            L, N, Np = Ls(P, s), Ns(P, s), Nps(P, s)
            lhs = padd(*[Ns(X, s) for X in pcs])
            rhs = padd(psc(1 + W ** (s - 1) + W ** (2 * (s - 1)), N),
                       psc(W ** s * t1.conjugate() + W ** (2 * s) * t2.conjugate(), L),
                       pmul(E(s - 1, U, V), padd(N, pstar(N))),
                       pmul(padd(mono(u ** s * t3.conjugate(), p), mono(v ** s * t4.conjugate(), q)), L),
                       pmul(padd(mono(u ** s * t5.conjugate(), p), mono(v ** s * t6.conjugate(), q)), pstar(L)))
            upd('2 raw N_s', pdiff(lhs, rhs))
            lhs = padd(*[Nps(X, s) for X in pcs])
            rhs = padd(psc(1 + W ** (s + 1) + W ** (2 * (s + 1)), Np),
                       psc(W ** s * t1 + W ** (2 * s) * t2, L),
                       pmul(E(s + 1, U, V), padd(Np, pstar(Np))),
                       pmul(padd(mono(u ** s * t3, p), mono(v ** s * t4, q)), L),
                       pmul(padd(mono(u ** s * t5, p), mono(v ** s * t6, q)), pstar(L)))
            upd('2 raw N\'_s', pdiff(lhs, rhs))
            lhs = padd(*[Ls(X, s) for X in pcs])
            rhs = padd(psc(1 + W ** s + W ** (2 * s), L), pmul(E(s, U, V), padd(L, pstar(L))))
            upd('2 raw L_s', pdiff(lhs, rhs))
        # ---- reduced forms on Lemma-7.1-type pieces
        P, a, NU = lemma71_piece(); nu = val(NU)
        pcs = seven(P, U, V, ts)
        cu = u * (t3 - t5).conjugate(); cv = v * (t4 - t6).conjugate(); g0 = W * t1 + W * W * t2
        for s in SODD:
            L = Ls(P, s)
            upd('2 L*=-L', pdiff(pstar(L), psc(-1, L)))
            if s % 3 == 0: upd('2 L=a nu^s', pdiff(L, mono(a * nu ** s, Z0)))
        for s in (1, 7, 13, 19, -5):                    # s = 1 mod 6
            L, N, Np = Ls(P, s), Ns(P, s), Nps(P, s)
            assert pnorm(L) > 1e-3
            Es1 = E(s - 1, U, V); Ep1 = E(s + 1, U, V)
            lhs = padd(*[Ns(X, s) for X in pcs])
            rhs = padd(psc(3, N), pmul(Es1, padd(N, pstar(N))),
                       pmul(padd(mono(W * t1.conjugate() + W * W * t2.conjugate(), Z0),
                                 mono(cu * u ** (s - 1), p), mono(cv * v ** (s - 1), q)), L))
            upd('2 N_s form (s=1 mod 6)', pdiff(lhs, rhs))
            C = padd(mono(g0, Z0), mono(u ** (s + 1) * cu.conjugate(), p), mono(v ** (s + 1) * cv.conjugate(), q))
            M = padd(Np, pstar(Np))
            lhs = padd(*[Nps(X, s) for X in pcs])
            rhs = padd(pmul(Ep1, M), pmul(C, L))
            upd('2 N\'_s form (s=1 mod 6)', pdiff(lhs, rhs))
            # star of the relation and the elimination
            st = padd(pmul(pstar(Ep1), M), psc(-1, pmul(pstar(C), L)))
            upd('2 starred sign', pdiff(pstar(rhs), st))
            el = padd(pmul(pstar(Ep1), rhs), psc(-1, pmul(Ep1, st)))
            upd('2 elimination (CE*+C*E)L', pdiff(el, pmul(padd(pmul(C, pstar(Ep1)), pmul(pstar(C), Ep1)), L)))
        for s in (3, 9, 15, 21, -3):                    # s = 3 mod 6
            N = Ns(P, s)
            lhs = padd(*[Ns(X, s) for X in pcs])
            rhs = padd(pmul(E(s - 1, U, V), padd(N, pstar(N))),
                       mono(a * nu ** s * (t1 + t2).conjugate(), Z0),
                       mono(a * nu ** s * cu * u ** (s - 1), p), mono(a * nu ** s * cv * v ** (s - 1), q))
            upd('2 (7.2) form', pdiff(lhs, rhs))
        # ---- elimination in 7.3(1): (3+E)X + E X* = R  =>  3 Y X = R (3 + E* - E)   (R real)
        for s in (1, 7, 13):
            Es = E(s - 1, U, V)
            X = {(random.randint(-2, 2), random.randint(-2, 2)): complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(5)}
            F = padd(pmul(padd(mono(3, Z0), Es), X), pmul(Es, pstar(X)))          # plays the role of R
            Y = padd(mono(3, Z0), Es, pstar(Es))
            lhs = psc(3, pmul(Y, X))
            rhs = padd(pmul(padd(mono(3, Z0), pstar(Es)), F), psc(-1, pmul(Es, pstar(F))))
            upd('2 elimination 3YX', pdiff(lhs, rhs))
            # coefficient of Z^p (or Z^q) in E + E*: nonzero whenever the exponent is nonzero
            EE = padd(Es, pstar(Es))
            for e in (p, q):
                if e != Z0:
                    assert abs(EE.get(e, 0)) > 1e-3, (name, s, e, EE)

for k in sorted(worst): print('%-34s max error %.2e' % (k, worst[k]))
print('configurations:', len(configs))

bad = [k for k in worst if not worst[k] < 1e-9]
print('failures: %d' % len(bad))
sys.exit(1 if bad else 0)
