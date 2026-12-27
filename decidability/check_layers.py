#!/usr/bin/env python3
"""List and test the integer isometries in the two-row panel construction.

python3 check_layers.py 01010011   # JSON arrays [a,b,c,d,x,y]
The forward map sends (u,v) to (a*u+b*v+x, c*u+d*v+y).
Use without an argument to run the finite checks.
"""
from __future__ import annotations

from collections import Counter
from itertools import product
import json
import sys

Motion = tuple[int, int, int, int, int, int]


def shift(x: int, y: int) -> Motion:
    return (1, 0, 0, 1, x, y)


def compose(m: Motion, n: Motion) -> Motion:
    a, b, c, d, x, y = m
    e, f, g, h, u, v = n
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h, x+a*u+b*v, y+c*u+d*v)


def motions(word: str) -> list[Motion]:
    if not word or set(word)-set("01"):
        raise ValueError("Supply a nonempty binary word.")
    L = len(word)
    B = [shift(0, 0), (1, 0, 0, -1, 0, L+1)]
    K = (0, 1, 1, 0, 0, 0)
    rows = [shift(i, j) for j in range(L) for i in (0, L)]
    W0 = [compose(r, op) for r in rows for op in B]
    W1 = rows + [compose(shift(i, L*int(bit)), compose(K, op))
                 for i, bit in enumerate(word) for op in B]
    return [compose(shift(2*L*i, 2*L*j), m)
            for i, j in product((0, 1), repeat=2)
            for m in (W1 if (i, j) == (1, 0) else W0)]


def cell(m: Motion, x: int, y: int) -> tuple[int, int]:
    """Lower left corner of image cell, checked by all four vertices."""
    a, b, c, d, u, v = m
    corners = [(u+a*s+b*t, v+c*s+d*t)
               for s, t in product((x, x+1), (y, y+1))]
    p, q = map(min, zip(*corners))
    if set(corners) != set(product((p, p+1), (q, q+1))):
        raise AssertionError(m)
    return p, q


def check(limit=7):
    words = 0
    for L in range(1, limit+1):
        for symbols in product('01', repeat=L):
            word = ''.join(symbols)
            W = motions(word)
            if len(W) != len(set(W)) or len(W) != 16*L:
                raise AssertionError((word, 'bad motion count'))
            # For every input unit square, test whether its whole image
            # lies in the target. Store each image as a GF(2) column.
            basis = {}
            target = (1 << (16*L*L))-1
            expected = Counter()
            for x, y in product(range(L), range(L+1)):
                cells = Counter(cell(m, x, y) for m in W)
                if any(min(p, q) < 0 or max(p, q) >= 4*L for p, q in cells):
                    raise AssertionError((word, x, y, "range"))
                if y == L*(word[x] == '0'):
                    expected.update(cells)
                column = sum(1 << (4*L*q+p) for (p, q), w in cells.items() if w % 2)
                while column:
                    key = column.bit_length()-1
                    if key not in basis:
                        basis[key] = column
                        break
                    column ^= basis[key]
                if not column:
                    raise AssertionError((word, 'nonunique linear solution'))
            if (max(expected.values()) != 1 or
                    sum(1 << (4*L*q+p) for p, q in expected) != target):
                raise AssertionError((word, 'incorrect target'))
            words += 1
    return words


if __name__ == '__main__':
    if len(sys.argv) == 2:
        print(json.dumps(motions(sys.argv[1]), separators=(',', ':')))
    else:
        print("Two-row panels verified:", check())
