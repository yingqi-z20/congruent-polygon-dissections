#!/usr/bin/env python3
"""Numerical check of the identities behind the last remark of section 7.5 of
README.md (quadratic edge moments under the placement (7.3)).

The origin is the centre o of T.  P is a convex polygon built to satisfy
Lemma 7.1, D = P + tau P as a formal sum (so L_s(D) = 0), tau: x -> conj(x) + c
with c purely imaginary, g3: x -> u x + t3, Theta: y -> uv conj(y),
g4 = Theta g3 tau, W = g3 D + g4 D.  With
    V_s(X)  = sum n^s Z^[n] int conj(x)^2 ds,
    V'_s(X) = sum n^s Z^[n] int |x|^2 ds
it checks, for s = 1, 7, 13, -5 and exact class exponents,
  (a) the symmetry relations of D:
        V_s(D) - V_s(D)^* = -2c N_s(D),  V'_s(D) - V'_s(D)^* = c (N_s(D) - N'_s(D)),
        N_s(D) and N'_s(D) self-adjoint;
  (b) V_s(W)  = E_{s-2} V_s(D) + 2 (Z^p u^{s-1} conj(t3) + Z^q v^{s-1} conj(t4)) N_s(D),
      V'_s(W) = E_s V'_s(D) + (Z^p u^{s+1} conj(t3) + Z^q v^{s+1} conj(t4)) N'_s(D)
                            + (Z^p u^{s-1} t3 + Z^q v^{s-1} t4) N_s(D);
  (c) with delta = c - 2i Im(u conj(t3)):
        v conj(t4) = u conj(t3) + delta,   t4 = (v/u) t3 - v delta,
      the two brackets of (b) equal  u conj(t3) E_{s-2} + delta Z^q v^{s-2}  and
      conj(u) t3 E_s - delta Z^q v^s,  and delta = 0 exactly when g3^{-1}(o) lies
      on the axis of tau (every fourth trial is of this kind);
  (d) the consistency identities  E_{s-2}^* V_s(W) = E_{s-2} V_s(W)^*  and
      E_s^* V'_s(W) = E_s V'_s(W)^*, which show that these moments give no new
      condition on the positions.
  (e) the cubic moment J_s(X) = sum n^s Z^[n] int conj(x)^3 ds:
        J_s(W) = E_{s-3} J_s(D) + 3 (Z^p u^{s-2} conj(t3) + Z^q v^{s-2} conj(t4)) V_s(D)
                               + 3 (Z^p u^{s-1} conj(t3)^2 + Z^q v^{s-1} conj(t4)^2) N_s(D),
      and with a = u conj(t3) the two brackets equal  a E_{s-3} + delta Z^q v^{s-3}  and
      a^2 E_{s-3} + (2 a delta + delta^2) Z^q v^{s-3};
  (f) the unit identities used for the divisibility by E_{s-3} E_{s-2} E_s:
        (u^{s-2} Z^p - v^{s-2} Z^q) - u E_{s-3} = -v^{s-3} (u + v) Z^q,
        E_s - v^2 E_{s-2} = u^{s-2} (u^2 - v^2) Z^p,   E_s - v^3 E_{s-3} = u^{s-3} (u^3 - v^3) Z^p,
        E_{s-2} - v E_{s-3} = u^{s-3} (u - v) Z^p.
The polygons here do not form a dissection; only the formal identities are
tested.  The helper definitions are taken from graded_check.py in the same
directory.  Standard library only; exit status 0 if all errors are below 1e-9.
"""
import os, sys, random, cmath, math

_here = os.path.dirname(os.path.abspath(__file__))
_src = open(os.path.join(_here, 'graded_check.py'), encoding='utf-8').read()
_m1 = '# ---------- 1. graded transformation rules'
_m2 = 'def lemma71_piece'
assert _m1 in _src and _m2 in _src, 'graded_check.py has changed; markers not found'
exec(_src[:_src.index(_m1)])                                    # G, Laurent polynomials, polygons, L_s, N_s, N'_s
exec(_src[_src.index(_m2):_src.index('worst = 0.0', _src.index(_m2))])   # lemma71_piece


def E(k, u, v):
    return padd(mono(u.val() ** k, u.cls()), mono(v.val() ** k, v.cls()))


def Vs(Q, s):          # sum n^s Z^[n] int conj(x)^2 ds, exact on each segment
    r = {}
    for n, a, b in Q:
        ac, bc = a.conjugate(), b.conjugate()
        r[n.cls()] = r.get(n.cls(), 0) + abs(b - a) * (ac * ac + ac * bc + bc * bc) / 3 * n.val() ** s
    return r


def Vps(Q, s):         # sum n^s Z^[n] int |x|^2 ds
    r = {}
    for n, a, b in Q:
        r[n.cls()] = r.get(n.cls(), 0) + abs(b - a) * (abs(a) ** 2 + (a * b.conjugate()).real + abs(b) ** 2) / 3 * n.val() ** s
    return r


def Js(Q, s):          # sum n^s Z^[n] int conj(x)^3 ds
    r = {}
    for n, a, b in Q:
        ac, bc = a.conjugate(), b.conjugate()
        r[n.cls()] = r.get(n.cls(), 0) + abs(b - a) * (ac ** 3 + ac * ac * bc + ac * bc * bc + bc ** 3) / 4 * n.val() ** s
    return r


random.seed(7)
worst = {}


def upd(k, x):
    worst[k] = max(worst.get(k, 0.0), x)


for trial in range(40):
    P, a = lemma71_piece()
    u = G(random.randrange(0, NT, 4), *random.choice([(1, 0), (2, 1), (1, 1), (1, -1)]))
    v = G(random.randrange(0, NT, 4), *random.choice([(0, 1), (2, 0), (-1, 0), (2, 2)]))
    p, q = u.cls(), v.cls()
    uu, vv = u.val(), v.val()
    c = 1j * random.uniform(-1.5, 1.5)
    t3 = complex(random.uniform(-2, 2), random.uniform(-2, 2))
    on_axis = trial % 4 == 0
    if on_axis:                              # g3^{-1}(o) = -conj(u) t3 on the axis Im x = Im c / 2
        t3 = -uu * complex(random.uniform(-2, 2), c.imag / 2)
    t4 = uu * vv * t3.conjugate() - vv * c
    tauP = indirect(P, ONE, c)
    D = [P, tauP]
    W = [direct(X, u, t3) for X in D] + [direct(X, v, t4) for X in D]
    # g4 P = Theta g3 tau P and g4 tau P = Theta g3 P, vertex by vertex
    for X, Y in ((direct(tauP, u, t3), direct(P, v, t4)), (direct(P, u, t3), direct(tauP, v, t4))):
        Z = indirect(X, u * v, 0j)
        upd('g4 = Theta g3 tau', max(abs(e1[1] - e2[1]) + abs(e1[2] - e2[2]) for e1, e2 in zip(Z, Y)))
    delta = c - 2j * (uu * t3.conjugate()).imag
    upd('(c) v conj(t4) = u conj(t3) + delta', abs(vv * t4.conjugate() - uu * t3.conjugate() - delta))
    upd('(c) t4 = (v/u) t3 - v delta', abs(t4 - vv / uu * t3 + vv * delta))
    o3 = -uu.conjugate() * t3
    upd('(c) delta = c - 2i Im(g3^-1 o)', abs(delta - (c - 2j * o3.imag)))
    if on_axis:
        upd('(c) delta = 0 on the axis', abs(delta))
    for s in (1, 7, 13, -5):
        def tot(f, S):
            return padd(*[f(X, s) for X in S])
        LD, ND, NpD = tot(Ls, D), tot(Ns, D), tot(Nps, D)
        upd('L_s(D) = 0', pnorm(LD))
        upd('(a) N_s(D) self-adjoint', pdiff(ND, pstar(ND)))
        upd("(a) N'_s(D) self-adjoint", pdiff(NpD, pstar(NpD)))
        A, C = tot(Vs, D), tot(Vps, D)
        upd('(a) V_s(D)', pdiff(padd(A, pscale(-1, pstar(A))), pscale(-2 * c, ND)))
        upd("(a) V'_s(D)", pdiff(padd(C, pscale(-1, pstar(C))), pscale(c, padd(ND, pscale(-1, NpD)))))
        B = padd(mono(uu ** (s - 1) * t3.conjugate(), p), mono(vv ** (s - 1) * t4.conjugate(), q))
        Bp = padd(mono(uu ** (s - 1) * t3, p), mono(vv ** (s - 1) * t4, q))
        Bpp = padd(mono(uu ** (s + 1) * t3.conjugate(), p), mono(vv ** (s + 1) * t4.conjugate(), q))
        Em, Es = E(s - 2, u, v), E(s, u, v)
        AW, CW = tot(Vs, W), tot(Vps, W)
        upd('(b) V_s(W)', pdiff(AW, padd(pmul(Em, A), pscale(2, pmul(B, ND)))))
        upd("(b) V'_s(W)", pdiff(CW, padd(pmul(Es, C), pmul(Bp, ND), pmul(Bpp, NpD))))
        upd('(c) first bracket', pdiff(B, padd(pscale(uu * t3.conjugate(), Em), mono(delta * vv ** (s - 2), q))))
        upd('(c) second bracket', pdiff(Bp, padd(pscale(uu.conjugate() * t3, Es), mono(-delta * vv ** s, q))))
        upd('(d) V_s(W)', pdiff(pmul(pstar(Em), AW), pmul(Em, pstar(AW))))
        upd("(d) V'_s(W)", pdiff(pmul(pstar(Es), CW), pmul(Es, pstar(CW))))
        E3 = E(s - 3, u, v)
        aa = uu * t3.conjugate()
        Br1 = padd(mono(uu ** (s - 2) * t3.conjugate(), p), mono(vv ** (s - 2) * t4.conjugate(), q))
        Br2 = padd(mono(uu ** (s - 1) * t3.conjugate() ** 2, p), mono(vv ** (s - 1) * t4.conjugate() ** 2, q))
        JD, JW = tot(Js, D), tot(Js, W)
        upd('(e) J_s(W)', pdiff(JW, padd(pmul(E3, JD), pscale(3, pmul(Br1, A)), pscale(3, pmul(Br2, ND)))))
        upd('(e) first bracket', pdiff(Br1, padd(pscale(aa, E3), mono(delta * vv ** (s - 3), q))))
        upd('(e) second bracket', pdiff(Br2, padd(pscale(aa * aa, E3), mono((2 * aa * delta + delta ** 2) * vv ** (s - 3), q))))
        upd('(f) unit 1', pdiff(padd(mono(uu ** (s - 2), p), mono(-vv ** (s - 2), q), pscale(-uu, E3)),
                               mono(-vv ** (s - 3) * (uu + vv), q)))
        upd('(f) unit 2', pdiff(padd(Es, pscale(-vv ** 2, Em)), mono(uu ** (s - 2) * (uu ** 2 - vv ** 2), p)))
        upd('(f) unit 3', pdiff(padd(Es, pscale(-vv ** 3, E3)), mono(uu ** (s - 3) * (uu ** 3 - vv ** 3), p)))
        upd('(f) unit 4', pdiff(padd(Em, pscale(-vv, E3)), mono(uu ** (s - 3) * (uu - vv), p)))

for k in sorted(worst):
    print('%-38s max error %.2e' % (k, worst[k]))
bad = [k for k in worst if not worst[k] < 1e-9]
print('failures: %d' % len(bad))
sys.exit(1 if bad else 0)
