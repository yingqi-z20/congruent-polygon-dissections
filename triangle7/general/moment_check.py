#!/usr/bin/env python3
"""Numerical sanity check of the second moments of README.md, section 7.4.

With all classes merged (Z = 1, so the star is plain complex conjugation) it
checks, in floating point,
  1. the transformation rules of L_s, N'_s (M10) and N_s (M01) under a direct
     motion x -> u x + t and an indirect motion x -> u conj(x) + t;
  2. the values on an equilateral triangle with centre o, side a and bottom
     edge horizontal (nu = -i):  L_s = 3 a nu^s, N'_s = 3 a nu^s o,
     N_s = 3 a nu^s conj(o) for 3 | s, and N'_1 = 0, N_1 = 2 |T|;
  3. additivity on the dissection of the triangle into three kites.
It is an illustration of the conventions, not part of any proof.

usage: moment_check.py        (prints three maximal errors, all about 1e-14)
"""
import cmath, random
random.seed(7)
w = cmath.exp(2j * cmath.pi / 3)

def edges(poly):            # counterclockwise polygon -> list of (outward normal, a, b)
    out = []
    for i in range(len(poly)):
        a, b = poly[i], poly[(i + 1) % len(poly)]
        t = (b - a) / abs(b - a)
        out.append((-1j * t, a, b))
    return out

def area(poly):
    return sum((poly[i].conjugate() * poly[(i + 1) % len(poly)]).imag for i in range(len(poly))) / 2

def orient(poly):
    return poly if area(poly) > 0 else poly[::-1]

def L(poly, s):             # sum n^s * length
    return sum(n ** s * abs(b - a) for n, a, b in edges(poly))

def M10(poly, s):           # sum n^s * int x ds
    return sum(n ** s * abs(b - a) * (a + b) / 2 for n, a, b in edges(poly))

def M01(poly, s):           # sum n^s * int conj(x) ds
    return sum(n ** s * abs(b - a) * ((a + b) / 2).conjugate() for n, a, b in edges(poly))

def direct(poly, u, t):
    return orient([u * x + t for x in poly])

def indirect(poly, u, t):
    return orient([u * x.conjugate() + t for x in poly])

# 1. transformation rules on a random polygon
ang = sorted(random.uniform(0, 2 * cmath.pi) for _ in range(9))
Q = [random.uniform(0.5, 2) * cmath.exp(1j * a) + (0.3 + 0.2j) for a in ang]
assert area(Q) > 0
u = cmath.exp(1j * 0.7391); t = 0.37 - 1.21j
worst = 0
for s in (1, 3, 5, 7, 9):
    worst = max(worst,
        abs(L(direct(Q, u, t), s) - u ** s * L(Q, s)),
        abs(L(indirect(Q, u, t), s) - u ** s * L(Q, s).conjugate()),
        abs(M10(direct(Q, u, t), s) - (u ** (s + 1) * M10(Q, s) + u ** s * t * L(Q, s))),
        abs(M10(indirect(Q, u, t), s) - (u ** (s + 1) * M10(Q, s).conjugate() + u ** s * t * L(Q, s).conjugate())),
        abs(M01(direct(Q, u, t), s) - (u ** (s - 1) * M01(Q, s) + u ** s * t.conjugate() * L(Q, s))),
        abs(M01(indirect(Q, u, t), s) - (u ** (s - 1) * M01(Q, s).conjugate() + u ** s * t.conjugate() * L(Q, s).conjugate())))
print('transformation rules, max error', worst)

# 2. values on an equilateral triangle with arbitrary centre, bottom edge horizontal
a = 1.7; o = 0.41 + 0.83j
h = a / (2 * 3 ** 0.5)
T = [o + complex(-a / 2, -h), o + complex(a / 2, -h), o + complex(0, 2 * h)]
nu = -1j
worst = 0
m0 = (T[0] + T[1]) / 2 - o          # midpoint of the edge with normal nu, relative to the centre
for s in (1, 3, 5, 7, 9, 15):
    if s % 3 == 0:
        c = 3 * a * nu ** s
        exp = (c, c * o, c * o.conjugate())
    elif s % 3 == 1:
        exp = (0, 0, 3 * a * nu ** s * m0.conjugate())
    else:
        exp = (0, 3 * a * nu ** s * m0, 0)
    worst = max(worst, abs(L(T, s) - exp[0]), abs(M10(T, s) - exp[1]), abs(M01(T, s) - exp[2]))
worst = max(worst, abs(M01(T, 1) - 2 * area(T)), abs(M10(T, 1)))
print('triangle values, max error', worst)

# 3. additivity on a dissection of the triangle into three kites P, rP, r^2 P
r = lambda x: w * (x - o) + o
mAB, mAC = (T[0] + T[1]) / 2, (T[0] + T[2]) / 2
P = [T[0], mAB, o, mAC]
pieces = [P, orient([r(x) for x in P]), orient([r(r(x)) for x in P])]
worst = 0
for s in (1, 3, 5, 9):
    worst = max(worst, abs(sum(L(p, s) for p in pieces) - L(T, s)),
                abs(sum(M10(p, s) for p in pieces) - M10(T, s)),
                abs(sum(M01(p, s) for p in pieces) - M01(T, s)))
print('additivity (kites), max error', worst)
