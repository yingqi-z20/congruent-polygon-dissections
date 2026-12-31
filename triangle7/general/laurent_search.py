# Search for solutions of  Delta | (A^* + kappa*B)  with Delta = A A^* - B B^*,
# A,B in N[z], A(1)+B(1)=7, both nonzero, exponents in [0,W].  kappa = +1 or -1.
# (one-variable necessary form of the first-order equation at the trivial torsion character)
import sys, itertools
from fractions import Fraction
W = int(sys.argv[1]); kappa = int(sys.argv[2])

def mul(a, b):
    r = {}
    for i, x in a.items():
        for j, y in b.items():
            r[i + j] = r.get(i + j, 0) + x * y
    return {k: v for k, v in r.items() if v}

def star(a):
    return {-k: v for k, v in a.items()}

def sub(a, b, c=1):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0) - c * v
    return {k: v for k, v in r.items() if v}

def divides(d, e):
    # Laurent polynomials as dicts; exact division over Q
    if not d:
        return not e
    if not e:
        return True
    dl, eh = max(d), max(e)
    lo_d, lo_e = min(d), min(e)
    e = {k: Fraction(v) for k, v in e.items()}
    while e:
        top = max(e)
        if top - dl + lo_d < lo_e:   # quotient would reach below lowest possible
            return False
        c = e[top] / d[dl]
        sh = top - dl
        for k, v in d.items():
            nv = e.get(k + sh, 0) - c * v
            if nv:
                e[k + sh] = nv
            else:
                e.pop(k + sh, None)
    return True

found = []
slots = [(e, ch) for ch in (0, 1) for e in range(W + 1)]
for combo in itertools.combinations_with_replacement(range(len(slots)), 7):
    A, B = {}, {}
    for idx in combo:
        e, ch = slots[idx]
        if ch == 0:
            A[e] = A.get(e, 0) + 1
        else:
            B[e] = B.get(e, 0) + 1
    if not A or not B:
        continue
    if min(min(A), min(B)) != 0:       # normalise by a common shift is not allowed (B shift matters); keep min over A only
        pass
    if min(A) != 0:
        continue
    if len(A) == 1 and len(B) == 1:
        continue
    D = sub(mul(A, star(A)), mul(B, star(B)))
    E = sub(star(A), B, -kappa)
    if not D:
        continue
    if divides(D, E):
        found.append((sorted(A.items()), sorted(B.items())))
print('W=%d kappa=%+d  non-monomial solutions: %d' % (W, kappa, len(found)))
for a, b in found[:60]:
    print('  A=%s  B=%s' % (a, b))

# classify: is there k with z^k A - z^-k B a single monomial?
def shifted_diff_is_monomial(A, B):
    A = dict(A); B = dict(B)
    for k in range(-3 * W - 3, 3 * W + 4):
        d = {}
        for e, v in A.items():
            d[e + k] = d.get(e + k, 0) + v
        for e, v in B.items():
            d[e - k] = d.get(e - k, 0) - v
        d = {e: v for e, v in d.items() if v}
        if len(d) == 1:
            return k, d
    return None
bad = 0
for a, b in found:
    r = shifted_diff_is_monomial(a, b)
    if r is None:
        bad += 1
        print('  NOT of pair-cancelling form: A=%s B=%s' % (a, b))
print('solutions not of the form z^k A - z^-k B = monomial: %d' % bad)
