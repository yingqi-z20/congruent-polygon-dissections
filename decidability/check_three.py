#!/usr/bin/env python3
"""Exact small determinants in 三项抵消分类.md. Python standard library only.

Formal monomial (a,b,c,d) stands for exponent
(a + b*r)*(-T) + (c + d*r)*conj(T), r = exp(pi*i/3).
"""
from collections import Counter
from itertools import permutations

ROOTS = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
ZERO = (0, 0, 0, 0)


def add(v, w):
    return tuple(a + b for a, b in zip(v, w))


def mul(v, w):
    a, b = v
    c, d = w
    return a*c-b*d, a*d+b*c+b*d  # r^2 = r-1


def norm(v):
    a, b = v
    return a*a + a*b + b*b


def trim(poly):
    return {key: value for key, value in poly.items() if value}


def determinant(matrix):
    n = len(matrix)
    result = Counter()
    for perm in permutations(range(n)):
        if any(not matrix[i][j] for i, j in enumerate(perm)):
            continue
        inv = sum(x > y for i, x in enumerate(perm) for y in perm[i+1:])
        product = {ZERO: (-1)**inv}
        for i, j in enumerate(perm):
            tmp = Counter()
            for v, coeff in product.items():
                for w, coeff2 in matrix[i][j].items():
                    tmp[add(v, w)] += coeff * coeff2
            product = trim(tmp)
        result.update(product)
    return trim(result)


def mixed_matrix(s):
    # B=(I+P^{-1})D^{-1}(I+P)-D' in the proof.
    mat = [[Counter() for _ in range(s)] for _ in range(s)]
    for i in range(s):
        t = ROOTS[(i * (6//s)) % 6]
        for a in (i, (i+1) % s):
            for b in (i, (i+1) % s):
                mat[a][b][t+(0, 0)] += 1
        mat[i][i][(0, 0)+t] -= 1
    return mat


def substitute(poly, z):
    out = Counter()
    for key, val in poly.items():
        out[add(key[:2], mul(key[2:], z))] += val
    return trim(out)


def check():
    # For s=3 the first derivative forces conj(T)=-r^2*T, r=exp(pi*i/3).
    third = determinant(mixed_matrix(3))
    third_special = substitute(third, ROOTS[2])
    if third_special or not third:
        raise ArithmeticError((third_special, third))
    six = determinant(mixed_matrix(6))
    norms = sorted(set((norm(v[:2]), norm(v[2:])) for v in six))
    if six.get(ZERO) != 12 or len(six) != 145:
        raise ArithmeticError(six)
    if {a for a, b in norms if a == b} != {0, 1, 3, 4}:
        raise ArithmeticError(norms)
    # norm(a,b)>4 if max(|a|,|b|)>2, by completing the square.
    for n in (1, 3, 4):
        shell = {(a, b) for a in range(-2, 3) for b in range(-2, 3)
                 if norm((a, b)) == n}
        if len(shell) != 6 or {mul(min(shell), z) for z in ROOTS} != shell:
            raise ArithmeticError(shell)
    results = []
    for i, z in enumerate(ROOTS):
        p = substitute(six, z)
        results.append((i, len(p), p.get((0, 0), 0)))
    expected = [(0, 0, 0), (1, 19, 6), (2, 37, 6),
                (3, 37, 6), (4, 19, 6), (5, 0, 0)]
    if results != expected:
        raise ArithmeticError(results)
    # Pure s=6 kernel vector, each component is a two-term polynomial.
    vector = [
        {(2, 1): -1, (1, 1): 1}, {(1, 2): 1, (1, 1): -1},
        {(1, 1): 1, (0, 2): -1}, {(1, 1): -1, (0, 1): 1},
        {(1, 1): 1, (1, 0): -1}, {(2, 0): 1, (1, 1): -1},
    ]
    for i, z in enumerate(ROOTS):
        p = Counter(vector[i])
        p.update(vector[(i+1) % 6])
        p.update({add(v, z): c for v, c in vector[(i+2) % 6].items()})
        if trim(p):
            raise ArithmeticError(trim(p))
    return third_special, norms, results


if __name__ == "__main__":
    third, pairs, rows = check()
    print("s=3, RJ a reflection, exact determinant", third)
    print("s=6, norm pairs", pairs)
    print("exponent, nonzero terms, constant term", rows)
    print("All three-term checks passed.")
