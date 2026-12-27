"""《四阶群限制再加上 22 份》的整数证书。Python 3.9+，标准库。"""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import lcm

from 核对短乘积 import options, tables


def indexed(n, p, reflect):
    """以首尾两项的乘积模 p 为键。"""
    result = defaultdict(list)
    for a, b in combinations_with_replacement(tables(n), 2):
        if len(a) + len(b) == 2:
            continue
        if reflect and tuple(sorted((a[::-1], b[::-1]))) < (a, b):
            continue
        if not reflect:
            biggest = sum(x*y for x, y in zip(sorted(a, reverse=True), sorted(b, reverse=True)))
            if biggest < p:
                continue
        result[a[0]*b[0] % p, a[-1]*b[-1] % p].append((a, b))
    return result


@lru_cache(None)
def transitions(a, b, used):
    return tuple(options(a, b, used))


def possible_orders(p, a, b, c, d):
    """用已取完的格子作状态，只保留能走到终点的过渡。"""
    @lru_cache(None)
    def viable(s, t):
        if s[-1] == len(b) and t[-1] == len(d):
            return (None,)
        return tuple((x, y, f, g)
                     for x, i, f in transitions(a, b, s)
                     for y, j, g in transitions(c, d, t)
                     if i+j and (i-j) % p == 0 and viable(x, y))

    forms = list(step_forms((a, b, c, d)))
    n = len(forms[0][0])
    positive = [unit(i, n) for i in range(n)]

    def visit(s, t, pivots, positive, last):
        for step in viable(s, t):
            if step is None:
                yield (), pivots
                continue
            x, y, f, g = step
            state = extend(forms, f, g, pivots, positive, last)
            if state is None:
                continue
            for later, completed in visit(x, y, *state):
                yield ((f, g),) + later, completed

    yield from visit((0,)*len(a), (0,)*len(c), [], positive, None)


def unit(i, n):
    return tuple(int(i == j) for j in range(n))


def add(v, w):
    assert len(v) == len(w)
    return tuple(x+y for x, y in zip(v, w))


def sub(v, w):
    assert len(v) == len(w)
    return tuple(x-y for x, y in zip(v, w))


def step_forms(arrays):
    """各非零项的指数是相邻指数差的前缀和。"""
    n = sum(map(len, arrays)) - len(arrays)
    k = 0
    for a in arrays:
        row = [(0,)*n]
        for _ in a[1:]:
            row.append(add(row[-1], unit(k, n)))
            k += 1
        yield row


def reduce_form(w, pivots):
    for j, v in pivots:
        if w[j]:
            w = tuple(v[j]*x-w[j]*y for x, y in zip(w, v))
    return w


def extend(forms, left, right, pivots, positive, last):
    a, b, c, d = forms
    pivots = pivots.copy()
    at = [add(a[i], b[j]) for i, j in left] + [add(c[i], d[j]) for i, j in right]
    for z in at[1:]:
        w = reduce_form(sub(z, at[0]), pivots)
        if not any(w):
            continue
        if max(w) <= 0 or min(w) >= 0:
            return None
        j = next(i for i, x in enumerate(w) if x)
        if w[j] < 0:
            w = tuple(-x for x in w)
        pivots.append((j, w))
    if last is not None:
        positive = positive + [sub(at[0], last)]
    if any(max(reduce_form(x, pivots)) <= 0 for x in positive):
        return None
    return pivots, positive, at[0]


def recover(arrays, pivots):
    """由等次幂关系和严格单调条件恢复相邻指数差。"""
    n = sum(map(len, arrays)) - 4
    assert len(pivots) == n-1
    values = [Fraction(1)]*n
    for i, row in reversed(pivots):
        values[i] = -sum(values[j]*x for j, x in enumerate(row) if i != j)/row[i]
    assert min(values) > 0
    scale = lcm(*(x.denominator for x in values))
    steps = iter(int(scale*x) for x in values)
    polynomials = []
    for a in arrays:
        poly = [a[0]]
        for x in a[1:]:
            poly.extend([0]*(next(steps)-1))
            poly.append(x)
        polynomials.append(tuple(poly))
    return tuple(polynomials)


def multiply(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return tuple(out)


def det(a, b, c, d):
    return sub(multiply(a, b), multiply(c, d))


def divide(a, b, p):
    x = list(a)
    quotient = []
    while len(x) >= len(b):
        q = x[-1]*pow(b[-1], -1, p) % p
        quotient.append(q)
        for j, v in enumerate(reversed(b), 1):
            x[-j] -= v*q
        assert x.pop() % p == 0
    if any(y % p for y in x):
        return ()
    return tuple(reversed(quotient))


@lru_cache(None)
def partners(a):
    """精确自相关相同的所有非负次数表，端点都非零。"""
    target = multiply(a, a[::-1])
    out = []
    for places in combinations_with_replacement(range(len(a)), sum(a)):
        if places[0] != 0 or places[-1] != len(a)-1:
            continue
        e = tuple(places.count(i) for i in range(len(a)))
        if multiply(e, e[::-1]) == target:
            out.append(e)
    return out


def rank_two(M):
    (A, C, E, U), (D, B, V, F), *_ = M
    pivot = det(A, B, C, D)
    assert sum(pivot) != 0
    for row in M[2:]:
        for j in (2, 3):
            first = multiply(row[j], pivot)
            second = multiply(row[0], det(M[0][j], B, C, M[1][j]))
            third = multiply(row[1], det(A, M[1][j], D, M[0][j]))
            if any(sub(sub(first, second), third)):
                return False
    return True


def survives(p, r, quadruple):
    a, b, c, d = quadruple
    assert not any(x % p for x in det(a, b, c, d))
    assert r*r//4 < p
    assert not (a == b[::-1] and c == d[::-1])
    for (A, B), (C, D) in product([(a, b), (b, a)], [(c, d), (d, c)]):
        for E, F in product(partners(A), partners(B)):
            U = divide(multiply(E, C[::-1]), A[::-1], p)
            V = divide(multiply(F, D[::-1]), B[::-1], p)
            if sum(U) != p-r or sum(V) != p-r:
                continue
            if any(x % p for x in det(V, A, E, D) + det(F, C, U, B)):
                continue
            M = [(A, C, E, U), (D, B, V, F),
                 (E[::-1], U[::-1], A[::-1], C[::-1]),
                 (V[::-1], F[::-1], D[::-1], B[::-1])]
            if rank_two(M):
                return True
    return False


def compute(p, r):
    small = indexed(r, p, True)
    large = indexed(p-r, p, False)
    count = 0
    answers = []
    for key in sorted(small.keys() & large.keys()):
        for (a, b), (c, d) in product(small[key], large[key]):
            for order, pivots in possible_orders(p, a, b, c, d):
                if c == d and tuple((f, tuple(sorted((j, i) for i, j in g)))
                                    for f, g in order) < order:
                    continue
                q = recover((a, b, c, d), pivots)
                if q is None:
                    continue
                count += 1
                if survives(p, r, q):
                    answers.append(' '.join(''.join(map(str, poly)) for poly in q))
    print(f'p={p}, r={r}, 候选 {count}, 剩余 {answers}')
    return count, answers


if __name__ == '__main__':
    expected = ['11111 131 10401 141', '131 131 21012 6', '11111 14 1104 141']
    for r, n in enumerate([0, 13, 8, 16], 2):
        count, answers = compute(11, r)
        assert count == n
        assert sorted(answers) == (sorted(expected) if r == 5 else [])
