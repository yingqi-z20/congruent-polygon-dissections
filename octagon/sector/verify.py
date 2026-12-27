"""Exact integer certificate for a regular 6a-gon cut into 10a copies.

Cells are stored in oblique coordinates. Angles and lengths are never rounded.
Standard library only. Run e.g. python3 verify.py 1 2 3 4 5 7 12.
"""
from collections import Counter
import json
from pathlib import Path
import sys

M = 15
BOARDS = json.loads(Path(__file__).with_name('boards.json').read_text())


def check(condition, what):
    if not condition:
        raise ValueError(what)


def template():
    """Yield (board, i, j, swap, arm, sign) for each prototype triangle."""
    check(len(BOARDS) == 2, 'board count')
    for b, pack in enumerate(BOARDS):
        seen = Counter()
        for i, j, u, v, h, t in pack:
            check(all(type(x) == int for x in (i,j,u,v,h,t)), 'nonintegral code')
            check(all(abs(x) == 1 for x in (u,v,h,t)), 'step must be a sign')
            p, q = (i, j), (i+u, j+v)
            w, x, y = (i+u, j), (i+u+h, j+v), (i, j+t)
            seen.update([p, q, w, x, y])
            yield b, *w, 0, 0, -u
            yield b, *x, 0, 0, -h
            yield b, *y, 1, 0, -t
            yield b, *w, 1, 0, v
            yield b, *y, 0, 1, -t
            yield b, *x, 1, 1, -h
        desired = Counter((i, j) for i in range(M-b) for j in range(M-b-i))
        check(seen == desired, f'invalid five-cell packing for D_{M-b}')


def triangle(b, i, j, swap):
    """Vertices in coordinates multiplied by 2. swap=1 interchanges axes."""
    shape = [(0,0),(2,0),(1,1)] if b == 0 else [(2,0),(2,2),(1,1)]
    pts = [(2*i+u, 2*j+v) for u,v in shape]
    return tuple(sorted((v,u) if swap else (u,v) for u,v in pts))


def prototype(a):
    """A term (r, pts) means V_r times x/2 + V_(r+1) times y/2 at each vertex."""
    n = 6*a
    for b, i, j, swap, arm, s in template():
        at = (n//2 if s < 0 else 0) - arm
        yield at % n, triangle(b, i, j, swap)


def motions(a):
    """(k,e,d) sends z to R^k(z+d) or R^k conjugate(z+d), R=exp(2pi i/n)."""
    for k in range(6*a):
        yield k, 1, 0
    for k in range(2*a):
        yield 3*k, 1, 1
        yield 3*k+2, -1, 1


def transform(n, term, motion):
    r, pts = term
    k, e, d = motion
    if d:
        # Add the same vector V_0 to every prototype triangle. Determine
        # its two coordinates in the basis V_r, V_(r+1) from their indices.
        change = {0: (2,0), n//2: (-2,0), n-1: (0,2), n//2-1: (0,-2)}
        dx, dy = change[r]
        pts = tuple((x+dx, y+dy) for x,y in pts)
    if e == -1:
        r = -r-1
        pts = tuple((y,x) for x,y in pts)
    return (r+k) % n, tuple(sorted(pts))


def audit(a):
    check(type(a) == int and a > 0, 'need a positive integer')
    n = 6*a
    Q, G = list(prototype(a)), list(motions(a))
    check(len(Q) == 270 and len(G) == 10*a, 'incorrect sizes')
    covered = Counter(transform(n, q, g) for g in G for q in Q)
    goal = Counter((j, triangle(b, i, t, s)) for j in range(n)
                   for b in (0,1) for i in range(M-b)
                   for t in range(M-b-i) for s in (0,1))
    check(covered == goal and all(c == 1 for c in covered.values()),
          'wrong triangle multiplicities')
    return n, len(G), len(Q), len(covered)


if __name__ == '__main__':
    for arg in (sys.argv[1:] or [1,2,3,4,5,7,12]):
        n, k, per, total = audit(int(arg))
        print(f'OK: {n} sides, {k} copies, {per} triangles per copy, {total} covered once')
