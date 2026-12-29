"""Exact check for the 8-gon, 10 placements, using only Python's standard library.

No call to the search or SAT programs. See README.md for the reduction.
"""
import json
import lzma
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import gcd
from pathlib import Path

if not __debug__:
    raise RuntimeError("Please run without -O")


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def initial(i, j):
    # Columns (lambda,a,b,t,s,c-s). Inequalities are nonnegative, or
    # positive if marked. 7s/5 < c-s < 10s/7 contains sqrt(2)*s.
    lower = (0, 0, 0, 0, -7, 5)
    upper = (0, 0, 0, 0, 10, -7)
    e = [tuple(s*int(k == m) for k in range(6))
         for m, s in enumerate((1, i, j, 1))]
    V = e+[(0, 0, 0, 0, 5, 7), (0, 0, 0, 0, 7, 10)]
    C = tuple(zip(e+[lower, upper], (True, False, False, True, True, True)))
    return V, C


def rank4(rows):
    """The common active walls must cut ambient dimension down to two."""
    pivots = []
    for w in rows:
        for j, u in pivots:
            if w[j]:
                w = [a*u[j]-b*w[j] for a, b in zip(w, u)]
        if any(w):
            pivots.append((next(j for j, v in enumerate(w) if v), w))
            if len(pivots) == 4:
                return True
    return False


def split(V, C, h):
    D = {v: dot(v, h) for v in V}
    P = [v for v in V if D[v] > 0]
    N = [v for v in V if D[v] < 0]
    zero = [v for v in V if D[v] == 0]
    walls = {v: frozenset(w for w, _ in C if not dot(v, w)) for v in V}
    for v, w in product(P, N):
        if rank4(walls[v] & walls[w]):
            z = [D[v]*b-D[w]*a for a, b in zip(v, w)]
            g = gcd(*z)
            zero.append(tuple(a//g for a in z))
    return ((P+zero, C+((h, False),)),
            (N+zero, C+((tuple(-i for i in h), True),)))


def positive(V, C, margin, strict):
    """Test margin >= 0 (strict=True means > 0) at every allowed point."""
    if min(margin) < 0:
        return False
    if not strict or min(margin) > 0:
        return True
    face = [v for v, t in zip(V, margin) if t == 0]
    return any(s and all(dot(v, w) == 0 for v in face) for w, s in C)


def faces(r, p, V):
    k, sign, i, j, l = p
    assert all(type(c) is int for c in p) and sign in (-1, 1)
    # P is invariant under y -> -y. Perturb x by eps, pre-sign y by -2eps.
    coords = []
    for lam, a, b, t, s, z in V:
        x = k*lam - s - (1-r)*z
        y = i*a+j*b+l*t + s + r*z
        coords.append((x, y, s, z))
    for dx, dy in product((-1, 0, 1), repeat=2):
        if dx or dy:
            yield ([s+z+(s if dx*dy else 0)-dx*x-dy*y
                    for x, y, s, z in coords], dx-2*dy > 0)


@cache
def choices(p, fold=False):
    # Each map has horizontal step, multiplier on y, and constant
    # vertical shift in the basis a,b,t. Invert one, apply all five.
    shifts = [(0, 1, 0, 0, 0), (1, 1, 1, 0, 0), (1, -1, 1, 0, -1),
              (0, 1, 0, 1, 0), (0, -1, 0, 1, -1)]
    k, sign, x, y, z = p
    ans = set()
    for e in (-1, 1):
        for u, r, a, b, t in shifts:
            d = sign*r
            X, Y, Z = x-e*sign*a, y-e*sign*b, z-e*sign*t
            tile = set()
            for h, f, i, j, l in shifts:
                delta = d*f
                A, B, T = X+e*delta*i, Y+e*delta*j, Z+e*delta*l
                if fold:  # b = -2a+2t
                    A, B, T = A-2*B, 0, T+2*B
                tile.add((k+e*(h-u), delta, A, B, T))
            assert len(tile) == 5 and p in tile
            ans.add(frozenset(tile))
    return ans


def conflict(I, O, fold, counts):
    assert I and not (I & O)
    avail = {p: [s for s in choices(p, fold) if not (s & O)] for p in I}

    def possible(todo, used):
        counts['branches'] += 1
        if not todo:
            return True
        blocks = min(([s for s in avail[p] if s.isdisjoint(used)]
                      for p in todo), key=len)
        return any(possible(todo - b, used | b) for b in blocks)

    assert not possible(I, frozenset()), "conflict has a solution"


def walk(node, V, C, counts, fold=False, special=None):
    counts['nodes'] += 1
    assert V and len(set(V)) == len(V)
    assert all(min(dot(v, w) for v in V) >= 0 and
               (not s or max(dot(v, w) for v in V) > 0) for w, s in C)
    if len(node) == 3:
        h, plus, minus = node
        assert len(h) == 6 and all(type(x) is int for x in h)
        left, right = split(V, C, tuple(h))
        walk(plus, *left, counts, fold, special)
        walk(minus, *right, counts, fold, special)
        return
    r, data = node
    if r == 'r':
        x, y = data
        assert type(x) is type(y) is int
        assert (abs(x), abs(y)) in {(1, 0), (0, 1), (1, 1), (3, 1), (1, 2)}
        t = sum(v[3] for v in V)
        d = sum(x*v[1]+y*v[2] for v in V)
        assert t > 0 and all(t*(x*v[1]+y*v[2]) == d*v[3] for v in V)
        counts['rational'] += 1
    elif r == 's':
        assert not fold and all(2*v[1]+v[2] == 2*v[3] for v in V)
        for lam, a, b, t, s, _ in V:
            v, h = t-a, 2*a-t
            assert 0 <= h <= min(s, v) and 7*(lam-v) <= 12*s
            assert 5*lam <= 13*s
        counts['special'] += 1
        if special:
            special(V, C, counts)
    else:
        assert r in (0, 1)
        I, O = (frozenset(map(tuple, group)) for group in data)
        if fold:
            assert all(p[3] == 0 for p in I | O)
        for p in I:
            assert all(positive(V, C, f, st) for f, st in faces(r, p, V))
        for p in O:
            assert any(positive(V, C, [-i for i in f], not st)
                       for f, st in faces(r, p, V))
        conflict(I, O, fold, counts)
        counts['conflicts'] += 1


def check(special=None):
    with lzma.open(Path(__file__).with_name('corners.json.xz'), 'rt') as f:
        trees = json.load(f)
    counts = Counter()
    for (i, j), tree in zip(product((-1, 1), repeat=2), trees, strict=True):
        walk(tree, *initial(i, j), counts, special=special)
    return counts


if __name__ == '__main__':
    print('corners verified', dict(check()))
