#!/usr/bin/env python3
"""Exact post-processing of the orientation census (see 朝向普查.md).

Reads the lines printed by census.cpp, repeats every test with exact integer
arithmetic, groups the survivors into classes and prints one representative per
class together with its invariants.

Element index e in [0,2m): e<m is the rotation xi^e, e>=m is the reflection
x -> xi^(e-m) conj(x).

Equivalences used for the classes (each preserves conditions N1-N4):
  * change of prototype:        a_i -> a_i a_j^{-1};
  * automorphisms of D_m:       xi -> xi^t, S -> S xi^c, with t a unit and
                                c arbitrary (tilt) or a multiple of m/3
                                (med, edge); for 3 !| m only c = 0 is used.
The automorphisms with t != +-1 are Galois twists, not isometries.

usage: census_post.py [-q] [-o DIR] file [file ...]      (standard library only)
"""
import sys
from math import gcd
from fractions import Fraction


def cyclotomic(n, cache={}):
    if n in cache:
        return cache[n]
    # x^n - 1 divided by all Phi_d, d | n, d < n
    num = [-1] + [0] * (n - 1) + [1]
    for d in range(1, n):
        if n % d == 0:
            num = polydiv(num, cyclotomic(d))[0]
    cache[n] = num
    return num


def polydiv(a, b):
    a = a[:]
    q = [0] * max(1, len(a) - len(b) + 1)
    for i in range(len(a) - len(b), -1, -1):
        c = a[i + len(b) - 1] // b[-1]
        assert c * b[-1] == a[i + len(b) - 1]
        q[i] = c
        if c:
            for j, bj in enumerate(b):
                a[i + j] -= c * bj
    return q, a[:len(b) - 1]


def reduce_mod_phi(vec, m):
    """vec: coefficient list mod x^m-1; returns remainder mod Phi_m (tuple)."""
    phi = cyclotomic(m)
    return tuple(polydiv(list(vec) + [0] * max(0, len(phi) - len(vec)), phi)[1])


def conv(a, b, m):
    r = [0] * m
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    r[(i + j) % m] += ai * bj
    return r


class Group:
    def __init__(self, m):
        self.m = m

    def mul(self, a, b):
        m = self.m
        ra, rb = a >= m, b >= m
        ka, kb = a % m, b % m
        k = (ka - kb) % m if ra else (ka + kb) % m
        return k + m if ra != rb else k

    def inv(self, a):
        return a if a >= self.m else (-a) % self.m


def freq_vectors(picks, m, j):
    """coefficient vectors of A_j, A_{-j}, B_j, B_{-j} as polynomials in xi."""
    A, Am, B, Bm = [0] * m, [0] * m, [0] * m, [0] * m
    for e in picks:
        k = e % m
        if e < m:
            A[j * k % m] += 1
            Am[-j * k % m] += 1
        else:
            B[j * k % m] += 1
            Bm[-j * k % m] += 1
    return A, Am, B, Bm


def target_nonzero(m, typ, j):
    has3, even = m % 3 == 0, m % 2 == 0
    if typ == 'edge':
        return j % 3 == 0
    base = (j % 3 == 0) if has3 else True
    sign = (j % 2 == 1) if even else True
    return base and sign


def exact_first_order(picks, m, typ):
    """returns (ok, singular frequency list)."""
    zero = None
    sing = []
    for j in range(1, m):
        A, Am, B, Bm = freq_vectors(picks, m, j)
        d = [x - y for x, y in zip(conv(A, Am, m), conv(B, Bm, m))]
        if any(reduce_mod_phi(d, m)):
            continue
        sing.append(j)
        if target_nonzero(m, typ, j):
            if typ == 'tilt':
                return False, sing
            if not any(reduce_mod_phi(A, m)):
                return False, sing
            diff = [x - y for x, y in zip(A, Bm)] if typ == 'med' else [x + y for x, y in zip(A, Bm)]
            if any(reduce_mod_phi(diff, m)):
                return False, sing
    return True, sing


def regular_matrix(picks, m):
    G = Group(m)
    n = 2 * m
    M = [[0] * n for _ in range(n)]
    for h in range(n):
        for e in picks:
            M[h][G.mul(h, e)] += 1
    return M


def corank_mod(M, p):
    M = [[x % p for x in row] for row in M]
    n = len(M)
    rank = 0
    for c in range(n):
        piv = next((r for r in range(rank, n) if M[r][c]), None)
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        iv = pow(M[rank][c], p - 2, p)
        M[rank] = [x * iv % p for x in M[rank]]
        for r in range(n):
            if r != rank and M[r][c]:
                f = M[r][c]
                M[r] = [(x - f * y) % p for x, y in zip(M[r], M[rank])]
        rank += 1
    return n - rank


def det_bareiss(M):
    M = [row[:] for row in M]
    n = len(M)
    prev = 1
    sign = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            piv = next((r for r in range(k + 1, n) if M[r][k]), None)
            if piv is None:
                return 0
            M[k], M[piv] = M[piv], M[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[-1][-1]


def v7(x):
    v = 0
    while x % 7 == 0:
        x //= 7
        v += 1
    return v


def phi(m):
    return sum(1 for t in range(1, m + 1) if gcd(t, m) == 1)


def thresholds(m, typ):
    has3, even = m % 3 == 0, m % 2 == 0
    if typ == 'med':
        delta = m // 2
    else:
        delta = m
    if not has3:
        need = phi(m)
    elif typ == 'edge' or even:
        need = phi(m) // 2
    else:
        need = phi(m)
    return delta, need


def partner(picks, m, typ):
    G = Group(m)
    has3 = m % 3 == 0
    for i in range(7):
        for j in range(7):
            if i == j:
                continue
            q = G.mul(picks[i], G.inv(picks[j]))
            if q == 0:
                continue
            if q < m:
                if has3 and q % (m // 3) == 0:
                    return True
            elif typ == 'med':
                k = q - m
                if k == 0 or (has3 and k % (m // 3) == 0):
                    return True
    return False


def generates(picks, m):
    g = m
    first = None
    for e in picks:
        if e < m:
            g = gcd(g, e)
        elif first is None:
            first = e - m
        else:
            g = gcd(g, (e - m - first) % m)
    return first is not None and g == 1


def automorphisms(m, typ):
    """generators of the type-preserving automorphism group (xi -> xi^t, S -> S xi^c)."""
    gens = []
    have = {1}
    for t in range(2, m):
        if gcd(t, m) != 1 or t in have:
            continue
        gens.append((t, 0))
        # close the generated subgroup of units
        frontier = list(have)
        while frontier:
            x = frontier.pop()
            for (g, _) in gens:
                y = x * g % m
                if y not in have:
                    have.add(y)
                    frontier.append(y)
    if typ == 'tilt':
        gens.append((1, 1))
    elif m % 3 == 0:
        gens.append((1, m // 3))
    return gens


def apply_aut(picks, m, t, c):
    out = []
    for e in picks:
        if e < m:
            out.append(e * t % m)
        else:
            out.append((((e - m) * t + c) % m) + m)
    return tuple(sorted(out))


def reprototype(picks, m):
    G = Group(m)
    res = set()
    for j in range(7):
        inv = G.inv(picks[j])
        res.add(tuple(sorted(G.mul(e, inv) for e in picks)))
    return res


def orbit(picks, m, typ, auts):
    seen = set()
    stack = [tuple(sorted(picks))]
    while stack:
        cur = stack.pop()
        if cur in seen:
            continue
        seen.add(cur)
        for nxt in reprototype(cur, m):
            if nxt not in seen:
                stack.append(nxt)
        for (t, c) in auts:
            nxt = apply_aut(cur, m, t, c)
            if nxt not in seen:
                stack.append(nxt)
    return seen


def structure(picks, m):
    """Recognise  {t, wt, w^2 t} + {u, v, s u, s v}  with s a reflection of D_m
    (left multiplication) and u, v of the same chirality.  Returns a label."""
    if m % 3:
        return '-'
    G = Group(m)
    w = m // 3
    picks = list(picks)
    labels = set()
    for i in range(7):
        e = picks[i]
        if e < m:
            tri = [e, (e + w) % m, (e + 2 * w) % m]
        else:
            tri = [m + (e - m + k * w) % m for k in range(3)]
        rest = picks[:]
        ok = True
        for x in tri:
            if x in rest:
                rest.remove(x)
            else:
                ok = False
                break
        if not ok:
            continue
        d = [x for x in rest if x < m]
        r = [x for x in rest if x >= m]
        if len(d) != 2 or len(r) != 2:
            if len(d) in (0, 4):
                labels.add('3+4same')
            continue
        # common reflection s with {s d0, s d1} = {r0, r1}
        for a, b in ((0, 1), (1, 0)):
            s0 = G.mul(r[a], G.inv(d[0]))
            s1 = G.mul(r[b], G.inv(d[1]))
            if s0 == s1:
                labels.add('3+2+2')
    if '3+2+2' in labels:
        return '3+2+2'
    return 'other' if not labels else sorted(labels)[0]


def describe(picks, m):
    d = sorted(e for e in picks if e < m)
    r = sorted(e - m for e in picks if e >= m)
    return 'rot[%s] refl[%s]' % (' '.join(map(str, d)), ' '.join(map(str, r)))


def main():
    """usage: census_post.py [-q] [-o DIR] file [file ...]
    -q      print only the classes that are not of the 3+2+2 form
    -o DIR  also write the full class list of every file to DIR/classes_m<m>_<type>.txt
    """
    args = sys.argv[1:]
    verbose = '-q' not in args
    outdir = None
    if '-o' in args:
        outdir = args[args.index('-o') + 1]
        del args[args.index('-o'):args.index('-o') + 2]
    files = [f for f in args if not f.startswith('-')]
    for fn in files:
        rows = {}
        m = typ = None
        for line in open(fn):
            w = line.split()
            if len(w) != 12:
                continue
            m, typ = int(w[0]), w[1]
            picks = tuple(int(x) for x in w[5:])
            rows[picks] = (w[2], int(w[3]), int(w[4]))
        if m is None:
            print('%s: empty' % fn)
            continue
        delta, need = thresholds(m, typ)
        auts = automorphisms(m, typ)
        # candidates whose valuation the C++ program could not decide (flag -1)
        undecided = [p for p, r in rows.items() if r[0] == 'N' and r[1] == -1]
        dropped = 0
        for p in undecided:
            if v7(det_bareiss(regular_matrix(p, m))) < delta:
                del rows[p]
                dropped += 1
        todo = set(rows)
        classes = []
        closed = True
        while todo:
            p = min(todo)
            orb = orbit(p, m, typ, auts)
            if not orb <= set(rows):
                closed = False
            todo -= orb
            classes.append((min(orb), len(orb)))
        head = ('m=%d type=%s raw=%d classes=%d closed=%s delta=%d need_s7=%d undecided=%d rejected=%d' %
                (m, typ, len(rows), len(classes), closed, delta, need, len(undecided), dropped))
        lines = []
        bad = 0
        tally = {}
        s7s = []
        for rep, size in sorted(classes):
            flag, vfloat, s7 = rows.get(rep, ('?', -99, -99))
            ok, sing = exact_first_order(rep, m, typ)
            M = regular_matrix(rep, m)
            s7x = corank_mod(M, 7)
            s7s.append(s7x)
            if sing:
                val = 'D(1)=0'
                okv = True
            else:
                det = det_bareiss(M)
                val = 'v7=%d' % v7(det)
                okv = v7(det) >= delta and (m % 2 == 0 or typ == 'edge')
            good = ok and okv and s7x >= need and partner(rep, m, typ) and generates(rep, m)
            if not good or s7x != s7:
                bad += 1
            st = structure(rep, m)
            tally[st] = tally.get(st, 0) + 1
            nsing = len(sing)
            line = ('%-36s size=%-6d s7=%-3d %s #sing=%d [%s]%s' %
                    (describe(rep, m), size, s7x, val, nsing, st, '' if good else '  EXACT-CHECK-FAILED'))
            lines.append(line)
            if verbose or (st != '3+2+2' and m % 2 == 1):
                print('  ' + line)
        summary = ('== %s | exact failures=%d | s7 range %d..%d | tally %s' %
                   (head, bad, min(s7s) if s7s else -1, max(s7s) if s7s else -1,
                    ' '.join('%s:%d' % kv for kv in sorted(tally.items()))))
        print(summary)
        if outdir:
            with open('%s/classes_m%d_%s.txt' % (outdir, m, typ), 'w') as fh:
                fh.write('# ' + summary + '\n')
                fh.write('# representative (rot[..]: rotations xi^k, refl[..]: reflections xi^k conj), orbit size among raw survivors,\n')
                fh.write('# s7 = corank mod 7, valuation or D(1)=0, number of singular frequencies, structure label\n')
                for line in lines:
                    fh.write(line + '\n')


if __name__ == '__main__':
    main()
