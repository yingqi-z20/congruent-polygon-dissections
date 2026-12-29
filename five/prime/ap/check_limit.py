"""Exact checks of the discrete calculations in the AP limiting argument.
No angle or relative order is sampled in the path calculation.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product


def require(ok, *detail):
    if not ok:
        raise ValueError(detail)


def scalar(offsets, n):
    f = []
    offsets = Counter(offsets)
    c = offsets.pop(0)
    for i in range(n):
        f.append((1-sum(m*f[i-d] for d, m in offsets.items() if d <= i))/Q(c))
    return f


def equations():
    # Half-turn limit, sections 3.2 / 3.3 of 薄层.
    # det = 4(1+C)^2 - C, for lag C corresponding to u.
    coefficients = Counter()
    for i, j in product((0, 1), repeat=2):
        coefficients[i+j] += 4
    coefficients[1] -= 1
    require(coefficients == {0: 4, 1: 7, 2: 4})
    require((3-7*Q(1, 2))/4 == Q(-1, 8))
    require(scalar((0, 0, 1, 2, 2), 3) == [Q(1, 2), Q(1, 4), Q(-1, 8)])
    # Small-gap recurrence, after v=1/(2k). All k>=2 have the same local
    # calculation at 2k+2. Additional checks below are regression tests.
    require(scalar((0, 1, 2, 3, 4), 50) == [1, 0, 0, 0, 0]*10)
    for k in range(2, 101):
        f = scalar((0, 1, 2*k, 4*k-1, 4*k), 2*k+3)
        require(f[-3:] == [0, 1, -1], k, f[-3:])
    print("recurrence signs passed")


def trees():
    for level, expected in [(2, {'11': 1, '2': -1}),
                            (3, {'111': -1, '12': 1, '21': 1, '3': -1})]:
        terms = {}
        constant = 0

        def visit(path, cost, sign):
            nonlocal constant
            if cost == level:
                terms[path] = sign
                return
            if cost > level:
                return
            constant += sign
            for j in range(1, 5):
                visit(path+str(j), cost+j, -sign)
        visit('', 0, 1)
        require(constant == 0 and terms == expected)
        print('path', level, constant, sorted(terms.items()))


def rotations():
    # Each record has exponents of lambda and u, then twice the vertical
    # part of the shift in units of Delta. Derive the order from (1).
    cases = 0
    for epsilon, l in product((1, -1), (2, 1)):
        d = 3-l
        placements = [(0, 0, 0), (-1, 0, l), (1, 0, -l),
                      (0, 1, d), (0, -1, -d)]

        def orient(row):
            return epsilon if row[1] else 1

        def ordered(s):
            return sorted(placements, key=lambda x: -s*orient(x)*x[2])
        root = orient(ordered(1)[0])
        require(root == (1 if l == 2 else epsilon))

        def step(s, j):
            source = ordered(s)[j]
            t = s*root*orient(source)
            goal = ordered(t)[0]
            require(t*root*(goal[2]-source[2]) == j)
            return t, goal[0]-source[0], goal[1]-source[1]

        def path(s, w):
            a = b = 0
            for ch in w:
                s, x, y = step(s, int(ch))
                a += x
                b += y
            return s, a, b

        for s, j in product((1, -1), range(5)):
            t, a, b = step(s, j)
            require(step(-s, j) == (-t, -a, -b))
            if j == 1:
                k = -epsilon*s if l == 2 else s
                require((t, a, b) == (epsilon*s, k, k))
            if j == 2:
                require((t, a, b) == ((root*s, -s, 0) if l == 2 else (root*s, 0, s)))
        s, a, b = path(1, '11')
        t, x, y = path(1, '2')
        require(s == 1 and t == root)
        k = (a-x, b-y)
        require(k == ((1-epsilon*(1+epsilon), -epsilon*(1+epsilon))
                      if l == 2 else (1+epsilon, epsilon)))
        require(k == (1, 0) or abs(k[1]) in (1, 2))
        cases += 1
        print('path 11/2', 'l2', l, 'd2', d, 'external sign', epsilon,
              'chart', root, 'lambda u', *k)
    require(cases == 4)


if __name__ == '__main__':
    equations()
    trees()
    rotations()
