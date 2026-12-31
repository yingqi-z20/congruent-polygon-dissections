#!/usr/bin/env python3
"""Linear-algebra check of the algebraic core of Theorem 4 (section 7.5) and of
the partial statements of section 7.7.

It was written for the second independent re-check of section 7 and is kept
here in a shortened form.  It does not use the Newton polytope argument of the
proof: the self-adjoint Laurent polynomial S of (7.2) is an unknown supported
in a window of exponents.

Unknowns, as a real vector space R^8:
    m = 3 conj(o) - conj(t1) - conj(t2),   c_u,   c_v,   gamma_0.
Constraints, all real-linear:
    A_s (s = 3 mod 6): some self-adjoint S satisfies
          E_{s-1} S = a nu^s (m - c_u u^{s-1} Z^p - c_v v^{s-1} Z^q)        (7.2)
    B_s (s = 1 mod 6): C_s E_{s+1}^* + C_s^* E_{s+1} = 0,
          C_s = gamma_0 + u^{s+1} conj(c_u) Z^p + v^{s+1} conj(c_v) Z^q     (Lemma 7.3(2))

Theorem 4 says: if p != q, and none of u, v, uv lies in mu_3, the solution
space is the line R (0, i, i, 0), i.e. m = 0, gamma_0 = 0, c_u = c_v purely
imaginary.  Part 1 computes the solution space numerically for many (u, v)
with u = zeta_u b^p, v = zeta_v b^q, zeta of odd order dividing 315 and b
generic.  Part 2 shows which values of s are needed.  Part 3 treats the four
excluded cases with many s and tests the relations stated in section 7.7.
Part 4 repeats some cases with larger windows for S.

Standard library only.  Exit status 0 means every check passed.
"""
import cmath, math, random, sys

NT = 315
TH = (1.0, math.sqrt(3) - 1)
Z0 = (0, 0)


def uval(k, e):
    return cmath.exp(2j * math.pi * k / NT + 1j * (TH[0] * e[0] + TH[1] * e[1]))


def padd(*ps):
    r = {}
    for p in ps:
        for e, c in p.items():
            r[e] = r.get(e, 0) + c
    return r


def psc(c, p):
    return {e: c * x for e, x in p.items()}


def pmul(p, q):
    r = {}
    for e, c in p.items():
        for f, d in q.items():
            g = (e[0] + f[0], e[1] + f[1])
            r[g] = r.get(g, 0) + c * d
    return r


def pstar(p):
    return {(-e[0], -e[1]): complex(c).conjugate() for e, c in p.items()}


def mono(c, e):
    return {tuple(e): c}


def nullspace(rows, n, tol=1e-8):
    """real nullspace by Gauss-Jordan elimination; returns (basis, smallest pivot, largest rejected pivot)"""
    M = [list(r) for r in rows]
    piv = []
    r = 0
    minp = float('inf')
    maxrej = 0.0
    for c in range(n):
        if r >= len(M):
            break
        best = max(range(r, len(M)), key=lambda i: abs(M[i][c]))
        if abs(M[best][c]) < tol:
            maxrej = max(maxrej, abs(M[best][c]))
            continue
        minp = min(minp, abs(M[best][c]))
        M[r], M[best] = M[best], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                Mr = M[r]
                M[i] = [x - f * y for x, y in zip(M[i], Mr)]
        piv.append(c)
        r += 1
    free = [c for c in range(n) if c not in piv]
    basis = []
    for fc in free:
        vec = [0.0] * n
        vec[fc] = 1.0
        for i, pc in enumerate(piv):
            vec[pc] = -M[i][fc]
        basis.append(vec)
    return basis, minp, maxrej


def window(B, line=None):
    if line is None:
        return [(i, j) for i in range(-B, B + 1) for j in range(-B, B + 1)]
    return [(i * line[0], i * line[1]) for i in range(-B, B + 1)]


def solve(cfg, sA=(3, 9), sB=(1, 7), B=2, nu=-1j, a=1.0, win=None):
    """solution space in (m, c_u, c_v, gamma_0); also the largest non-constant coefficient of S found"""
    ku, p, kv, q = cfg
    u, v = uval(ku, p), uval(kv, q)
    rows = []
    wnd = win if win is not None else window(B)
    pos = [e for e in wnd if e > Z0]
    nS = 1 + 2 * len(pos)
    nonconst = 0.0
    minp = float('inf')
    maxrej = 0.0
    for s in sA:
        E = padd(mono(u ** (s - 1), p), mono(v ** (s - 1), q))

        def F(y):
            m, cu, cv = complex(y[0], y[1]), complex(y[2], y[3]), complex(y[4], y[5])
            S = {Z0: y[6]}
            for i, e in enumerate(pos):
                z = complex(y[7 + 2 * i], y[8 + 2 * i])
                S[e] = z
                S[(-e[0], -e[1])] = z.conjugate()
            K = padd(mono(m, Z0), mono(-cu * u ** (s - 1), p), mono(-cv * v ** (s - 1), q))
            return padd(pmul(E, S), psc(-a * nu ** s, K))

        n = 6 + nS
        cols = []
        for j in range(n):
            y = [0.0] * n
            y[j] = 1.0
            cols.append(F(y))
        exps = sorted(set().union(*[set(c) for c in cols]))
        mat = []
        for e in exps:
            mat.append([complex(c.get(e, 0)).real for c in cols])
            mat.append([complex(c.get(e, 0)).imag for c in cols])
        basis, mp, mr = nullspace(mat, n)
        minp = min(minp, mp)
        maxrej = max(maxrej, mr)
        nonconst = max([nonconst] + [abs(x) for b in basis for x in b[7:]])
        # project the solutions (m, c_u, c_v, S) to (m, c_u, c_v) and keep the annihilator
        proj = [b[:6] for b in basis]
        if proj:
            ann, _, _ = nullspace(proj, 6)
        else:
            ann = [[1.0 if i == j else 0.0 for i in range(6)] for j in range(6)]
        for w in ann:
            rows.append(w + [0.0, 0.0])
    for s in sB:
        E = padd(mono(u ** (s + 1), p), mono(v ** (s + 1), q))

        def Fb(x):
            cu, cv, g0 = complex(x[2], x[3]), complex(x[4], x[5]), complex(x[6], x[7])
            C = padd(mono(g0, Z0), mono(u ** (s + 1) * cu.conjugate(), p), mono(v ** (s + 1) * cv.conjugate(), q))
            return padd(pmul(C, pstar(E)), pmul(pstar(C), E))

        cols = []
        for j in range(8):
            x = [0.0] * 8
            x[j] = 1.0
            cols.append(Fb(x))
        exps = sorted(set().union(*[set(c) for c in cols]))
        for e in exps:
            rows.append([complex(c.get(e, 0)).real for c in cols])
            rows.append([complex(c.get(e, 0)).imag for c in cols])
    basis, mp, mr = nullspace(rows, 8)
    minp = min(minp, mp)
    maxrej = max(maxrej, mr)
    sols = [(complex(b[0], b[1]), complex(b[2], b[3]), complex(b[4], b[5]), complex(b[6], b[7])) for b in basis]
    return sols, minp, maxrej, nonconst


def classify(cfg):
    """does (u, v) satisfy the hypothesis of Theorem 4; if not, which excluded cases apply"""
    ku, p, kv, q = cfg

    def in_mu3(k):
        return (3 * k) % NT == 0

    why = []
    if p == q:
        why.append('u/v root of unity')
    if p == Z0 and in_mu3(ku):
        why.append('u in mu_3')
    if q == Z0 and in_mu3(kv):
        why.append('v in mu_3')
    if (p[0] + q[0], p[1] + q[1]) == Z0 and in_mu3(ku + kv):
        why.append('uv in mu_3')
    return not why, why


def is_expected_line(sols, tol=1e-7):
    """solution space == R (m, c_u, c_v, gamma_0) = R (0, i, i, 0)"""
    if len(sols) != 1:
        return False
    m, cu, cv, g0 = sols[0]
    sc = max(abs(cu), 1e-30)
    return abs(m) / sc < tol and abs(g0) / sc < tol and abs(cu - cv) / sc < tol and abs(cu.real) / sc < tol


failures = 0

# ---------------- 1. sweep ----------------
TORS = [0, 105, 210, 63, 126, 45, 90, 35, 70, 175, 21, 7, 1, 15, 300]   # orders 1,3,3,5,5,7,7,9,9,9,15,45,315,21,21
EXPS = [(0, 0), (1, 0), (-1, 0), (2, 0), (-2, 0), (3, 0), (0, 1), (1, 1), (1, -1), (2, 1), (-1, -1), (2, 2),
        (-2, -2), (0, 2), (1, 2)]
cfgs = [(ku, p, kv, q) for p in EXPS for q in EXPS if (p, q) != (Z0, Z0) for ku in TORS for kv in TORS]


def degenerate(c):
    p, q = c[1], c[3]
    return p == Z0 or q == Z0 or p == q or (p[0] + q[0], p[1] + q[1]) == Z0 or p[0] * q[1] - p[1] * q[0] == 0


special = [c for c in cfgs if degenerate(c)]
others = [c for c in cfgs if not degenerate(c)]
rnd = random.Random(5)
full = len(sys.argv) > 1 and sys.argv[1] == 'full'
sample = special + rnd.sample(others, 1500) if full else rnd.sample(special, 2500) + rnd.sample(others, 400)
count = 0
exc = {}
gap_min = float('inf')
rej_max = 0.0
nonconst_max = 0.0
for i, cfg in enumerate(sample):
    hyp, why = classify(cfg)
    for nu in ((-1j, 1j) if full else ((-1j,) if i % 2 else (1j,))):
        sols, minp, maxrej, nonconst = solve(cfg, nu=nu)
        gap_min = min(gap_min, minp)
        rej_max = max(rej_max, maxrej)
        if hyp:
            count += 1
            nonconst_max = max(nonconst_max, nonconst)
            if not is_expected_line(sols):
                failures += 1
                print('   FAIL (hypothesis case)', cfg, nu, sols)
        else:
            exc.setdefault(tuple(why), set()).add(len(sols))
            if is_expected_line(sols):
                failures += 1
                print('   FAIL (excluded case gives the full conclusion)', cfg, nu)
print('1. hypothesis cases tested: %d, with s = 3, 9 and s = 1, 7 only; failures: %d' % (count, failures))
print('   smallest accepted pivot %.2e, largest rejected %.2e, largest non-constant coefficient of S %.2e'
      % (gap_min, rej_max, nonconst_max))
print('   excluded cases, real dimension of the solution space:')
for k in sorted(exc):
    print('     ', ', '.join(k), sorted(exc[k]))
if gap_min < 1e-4 or rej_max > 1e-9 or nonconst_max > 1e-9:
    failures += 1
    print('   FAIL: rank decisions not clear-cut')

# ---------------- 2. which s are needed ----------------
print('2. (dimension, equals the expected line) for several choices of s:')
for name, cfg in [('q=0, v order 5', (7, (1, 0), 63, Z0)), ('q=0, v order 9', (7, (1, 0), 35, Z0)),
                  ('p=0, u order 7', (45, Z0, 7, (1, 1))),
                  ('q=-p, uv order 5', (7, (1, 0), 56, (-1, 0))), ('q=-p, uv order 9', (7, (1, 1), 28, (-1, -1))),
                  ('q=2p', (7, (1, 0), 21, (2, 0))), ('generic', (7, (1, 0), 21, (0, 1)))]:
    hyp, why = classify(cfg)
    assert hyp, (name, why)
    out = []
    for sA, sB in (((3,), (1,)), ((3, 9), (1,)), ((3,), (1, 7)), ((3, 9), (1, 7))):
        sols = solve(cfg, sA=sA, sB=sB)[0]
        out.append((len(sols), is_expected_line(sols)))
    if out[-1] != (1, True):
        failures += 1
    print('   %-17s s=3;1: %s  s=3,9;1: %s  s=3;1,7: %s  s=3,9;1,7: %s' % ((name,) + tuple(out)))

# ---------------- 3. excluded cases and the statements of section 7.7 ----------------
SA = tuple(range(3, 3 + 6 * 12, 6))
SB = tuple(range(1, 1 + 6 * 12, 6))


def show(name, cfg, dim, claims, not_claimed=()):
    """claims must vanish on the solution space; relations in not_claimed must fail on it"""
    global failures
    sols, minp, maxrej, nonconst = solve(cfg, sA=SA, sB=SB)
    ku, p, kv, q = cfg
    u, v = uval(ku, p), uval(kv, q)

    def residual(fn):
        return max([abs(fn(m, cu, cv, g0, u, v)) / max(abs(m), abs(cu), abs(cv), abs(g0)) for (m, cu, cv, g0) in sols]
                   + [0.0])

    ok = len(sols) == dim and nonconst < 1e-9
    parts = []
    for label, fn in claims:
        r = residual(fn)
        ok = ok and r < 1e-9
        parts.append('%s: %.0e' % (label, r))
    for label, fn in not_claimed:
        r = residual(fn)
        ok = ok and r > 1e-3
        parts.append('[fails, as expected] %s: %.0e' % (label, r))
    if not ok:
        failures += 1
    print('   %-20s dim %d%s ; ' % (name, len(sols), '' if ok else '  FAIL') + ' ; '.join(parts))


print('3. excluded cases, s = 3 mod 6 and s = 1 mod 6 up to %d (residuals on a basis of the solution space):' % SB[-1])
g0_zero = ('gamma_0=0', lambda m, cu, cv, g0, u, v: g0)
m_zero = ('m=0', lambda m, cu, cv, g0, u, v: m)
cu_eq_cv = ('c_u=c_v', lambda m, cu, cv, g0, u, v: cu - cv)
re_cu = ('Re c_u=0', lambda m, cu, cv, g0, u, v: cu.real)
show('p=q, u=v', (7, (1, 0), 7, (1, 0)), 3,
     [g0_zero, m_zero, ('Re(c_u+c_v)=0', lambda m, cu, cv, g0, u, v: (cu + cv).real)],
     [('c_v=-conj(c_u)', lambda m, cu, cv, g0, u, v: cv + cu.conjugate())])
for od, kq in ((3, 105), (5, 63), (9, 35)):
    show('p=q, v/u order %d' % od, (7, (1, 0), 7 + kq, (1, 0)), 2,
         [g0_zero, m_zero, ('c_v=-conj(c_u)', lambda m, cu, cv, g0, u, v: cv + cu.conjugate())], [cu_eq_cv, re_cu])
for kv in (0, 105, 210):
    show('q=0, v=omega^%d' % (kv // 105), (7, (1, 0), kv, Z0), 3,
         [re_cu, ('(c_v-c_u)v^2=m', lambda m, cu, cv, g0, u, v: (cv - cu) * v * v - m),
          ('gamma_0=-v^2 conj(c_v-c_u)', lambda m, cu, cv, g0, u, v: g0 + v * v * (cv - cu).conjugate())], [cu_eq_cv])
for ku in (0, 105):
    show('p=0, u=omega^%d' % (ku // 105), (ku, Z0, 7, (1, 1)), 3,
         [('Re c_v=0', lambda m, cu, cv, g0, u, v: cv.real),
          ('(c_u-c_v)u^2=m', lambda m, cu, cv, g0, u, v: (cu - cv) * u * u - m),
          ('gamma_0=-u^2 conj(c_u-c_v)', lambda m, cu, cv, g0, u, v: g0 + u * u * (cu - cv).conjugate())], [cu_eq_cv])
for kk in (0, 105, 210):
    show('q=-p, uv=omega^%d' % (kk // 105), (7, (1, 0), (kk - 7) % NT, (-1, 0)), 2,
         [cu_eq_cv, re_cu, m_zero,
          ('gamma_0=-conj(gamma_0)(uv)^2', lambda m, cu, cv, g0, u, v: g0 + g0.conjugate() * (u * v) ** 2)], [g0_zero])

# ---------------- 4. larger windows for S ----------------
print('4. hypothesis cases with S supported in |e| <= 6 on a line, or in [-3,3]^2:')
for name, cfg, win in [('rank 1, q=0, v order 5', (7, (1, 0), 63, Z0), window(6, (1, 0))),
                       ('rank 1, q=-p, uv order 7', (7, (1, 0), 38, (-1, 0)), window(6, (1, 0))),
                       ('rank 1, q=2p', (7, (1, 0), 21, (2, 0)), window(6, (1, 0))),
                       ('rank 1, q=-2p', (7, (1, 0), 21, (-2, 0)), window(6, (1, 0))),
                       ('rank 1, q=3p', (7, (1, 0), 21, (3, 0)), window(6, (1, 0))),
                       ('rank 2 generic', (7, (1, 0), 21, (0, 1)), window(3)),
                       ('rank 2, q=0, v order 9', (7, (1, 1), 35, Z0), window(3))]:
    sols, minp, maxrej, nonconst = solve(cfg, win=win)
    good = is_expected_line(sols) and nonconst < 1e-9
    if not good:
        failures += 1
    print('   %-25s expected line: %s ; largest non-constant coefficient of S %.1e' % (name, good, nonconst))

print('failures: %d' % failures)
sys.exit(1 if failures else 0)
