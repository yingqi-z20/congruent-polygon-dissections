"""正十边形 18 份和 28 份的第二套路径检查。使用固定步长方格和有理正弦表。"""
from collections import Counter
from fractions import Fraction as F
from math import isqrt
from angles import constants

if not __debug__:
    raise RuntimeError("请启用断言")

U = 10**7
STEP = U//100
PAD = 71*U//10000
SINE = constants(20)


def sin9(j):
    k = j % 20
    t = SINE[min(k, 20-k)]
    return F(t if j % 40 < 20 else -t, SINE[-1])


def ring(items):
    """Laurent 多项式在 Z[V] 内求值。"""
    r = [0]*20
    for j, a in items:
        r[j % 20] += a
    for i in range(19, 7, -1):
        for j, c in ((2, 1), (4, -1), (6, 1), (8, -1)):
            r[i-j] += c*r[i]
    return r[:8]


def check(n):
    assert n in (18, 28)
    CORE = 28*U//100 if n == 18 else U//8
    design = 3 if n == 18 else 7
    p = [(0, 1)]
    powers = []
    for _ in range(7):
        powers.append(p)
        p = [(j+k, v) for k in (-1, 1) for j, v in p]

    params = [(1, -3, 0, 1), (24, 16, -6, -4),
              (-25, -23, 8, 7), (-3, -3, 1, 1)]

    if n == 28:
        params = [(20, 19, -5, -5), (-13, -23, 5, 7),
                  (17, 21, -3, -5), (-3, -7, 1, 2)]

    def expansion(row):
        return [(j, c*a) for i, c in enumerate(row) for j, a in powers[i]]

    def multiply(p, q):
        return [(i+j, x*y) for i, x in p for j, y in q]

    a, b, c, d = [expansion(row) for row in params]
    k = multiply(d, [(1, design), (-1, design)])
    parity = (a+k, c+k, b) if n == 18 else (a+k, b+c, multiply(d, [(0, 1), (5, -1)]))
    assert all(t % 2 == 0 for row in parity for t in ring(row))
    diff = multiply(a, a)+multiply(c, c)+multiply([(-i, -x) for i, x in b], b)
    assert ring(diff) == ring(multiply(multiply(d, d), [(j, (2 if n == 18 else 7)*x) for j, x in
                                 (powers[2]+powers[1]*2)]))
    g = 2*sin9(12)
    raw = [sum(h*g**i for i, h in enumerate(row)) for row in params]
    raw[3] *= design*g
    A, B, C, K = [round(h*U/2) for h in raw]
    assert 0 < A < B < C < K < 8*U
    normals = [(round(sin9(j+10)*U), round(sin9(j)*U)) for j in range(0, 20, 2)]
    edges = [[] for _ in range(9 if n == 18 else 7)]
    for e in range(40):
        h = (-1 if e >= 20 else 1)
        j, t = e % 5, 5+(2*(e//20) if n == 18 else 0)+e % 2
        u, v = (e+h) % 20, (e+2*h) % 20
        x, y = (round((sin9(2*u+k)+sin9(2*v+k))*U) for k in (10, 0))
        edges[j].append((t, x, y, e+1, u, v))
        edges[t].append((j, -x, -y, -e-1, u, v))

    def heights(x, y):
        assert abs(x)+abs(y) < 16*U
        even, odd = 0, 0
        for i in range(0, 10, 2):
            nx, ny = normals[i]
            even = max(even, abs(x*nx+y*ny))
            nx, ny = normals[i+1]
            odd = max(odd, abs(x*nx+y*ny))
        return even//U, odd//U

    def legal(x, y, q, pad):
        values = heights(x, y)
        t, gap = max(values), pad+32
        if q < 5:
            return t < A-gap or B+gap < t < C-gap
        return A+gap < t < B-gap or (t > C+gap and values[q % 2] < K-gap)

    def path(seq, end):
        i, x, y = 0, 0, 0
        p = []
        for l in seq:
            i, a, b, _, u, v = next(edge for edge in edges[i] if edge[3] == l)
            x += a
            y += b
            p.extend([(u, 1 if l > 0 else -1), (v, 1 if l > 0 else -1)])
            assert legal(x, y, i, CORE+2*len(seq))
        assert i == end
        return ring(p)

    if n == 18:
        assert path([1, -9, 34, -22], 1) == [0]*8
        inc = path([26, -34, 29, -25, 35, -29, 19, -13,
                    3, -19, 14, -2, 22, -34, 9, -1], 0)
    else:
        assert path([11, -9, 24, -22], 1) == [0]*8
        inc = path([26, -4, 14, -36, 26, -2, 27, -25, 35, -11], 0)
    assert inc == ring(multiply([(1, 1), (2, 1)], [(0, 1), (1, -3), (2, 3), (3, -1)]))
    assert 2*(2*sin9(11))*(2*sin9(1))**3*U+10 < CORE

    def breadth(s, t, limit):
        layer = {(0, s, t)}
        for depth in range(1, 7):
            future = set()
            for i, x, y in layer:
                for j, a, b, _, _, _ in edges[i]:
                    u, v = x+a, y+b
                    if not legal(u, v, j, PAD):
                        continue
                    if j < 5 and u*u+v*v < limit:
                        return depth
                    future.add((j, u, v))
            layer = future
        raise AssertionError((s, t))

    assert STEP**2 < 2*(PAD-12)**2
    counts = [Counter(), Counter()]
    limit = 425 if n == 18 else 592
    assert C+2 < F(limit, 100)*(sin9(9)*U-1)
    for x in range(0, (limit+1)*U//100, STEP):
        for y in range(0, (limit+1)*U//100, STEP):
            r = isqrt(x*x+y*y)
            if r+PAD+2 <= CORE:
                continue
            t = max(heights(x, y))
            if t > C+PAD+32 or A+PAD+32 < t < B-PAD-32:
                continue
            assert r > 2*PAD+10
            steps = breadth(x, y, (r-2*PAD-10)**2)
            counts[t > A+PAD+32][steps] += 1
    print(f"(10,{n}) 两步、四步、六步", [[c[i] for i in (2,4,6)] for c in counts])


if __name__ == "__main__":
    check(18)
    check(28)
