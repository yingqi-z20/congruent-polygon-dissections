"""正三角形保向七等分。用有理数和三次单位根检查 infinite7.md 第 5 节。

运行 python3 terminal.py。只需标准库，请勿关闭断言。
"""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product

# (r,s) 表示 r + s ω。全程只用整数和分数。


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def neg(x):
    return -x[0], -x[1]


def mul(x, y):
    return x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1]


def bar(x):
    return x[0] - x[1], -x[1]


def div(x, y):
    a, b = mul(x, bar(y))
    d, e = mul(y, bar(y))
    assert d and not e
    return Fraction(a, d), Fraction(b, d)


ZERO, ONE, R, S = (0, 0), (1, 0), (0, 1), (-1, -1)
ROOTS = (ONE, R, S)


def times(k, x):
    return k * x[0], k * x[1]


# 三元组 (c,x,y) 表示平面指数 c + x a + y b。


def plus(a, b):
    return tuple(map(add, a, b))


def minus(a, b):
    return tuple(add(x, neg(y)) for x, y in zip(a, b))


def scale(a, c):
    return tuple(mul(x, c) for x in a)


def rotate(a, i):
    return scale(a, ROOTS[i % 3])


Z, T = (ZERO,) * 3, (ONE, ZERO, ZERO)
A, B = (ZERO, ONE, ZERO), (ZERO, ZERO, ONE)


def determinant(matrix):
    # 单项式表示成 (平面指数, 有符号系数)。
    result = Counter()
    for perm in permutations(range(len(matrix))):
        inv = sum(j > k for i, k in enumerate(perm) for j in perm[:i])
        for terms in product(*(matrix[i][j] for i, j in enumerate(perm))):
            exponent = Z
            weight = (-1) ** inv
            for u, sign in terms:
                exponent = plus(exponent, u)
                weight *= sign
            result[exponent] += weight
    return {x: v for x, v in result.items() if v}


def make(q, high):
    # q 是指数，实际朝向为 ω^q。
    motions = [(0, 1, Z), (1, 1, Z), (2, 1, T), (q, 1, A), (q, -1, B)]
    if not high:
        matrix = [[[] for _ in range(6)] for _ in range(6)]
        for i in range(6):
            for k, sign, x in motions:
                j = (k + i) % 3 + 3 * ((i >= 3) ^ (sign < 0))
                matrix[i][j].append((rotate(x if i < 3 else minus(Z, x), i), 1))
    else:
        matrix = [[[] for _ in range(3)] for _ in range(3)]
        for i in range(3):
            for k, sign, x in motions:
                # 将平面指数统一乘 2，避免分母。两项的系数都是 sign。
                v = plus(scale(x, (2, 0)), plus(plus(A, B), T))
                u = rotate(plus(minus(A, B), T), k - q)
                v = rotate(plus(v, scale(u, (-sign, 0))), i)
                matrix[i][(i + k) % 3].extend([(v, sign), (minus(Z, v), sign)])
    return determinant(matrix)


def normalized(eq):
    # 只保留真正的直线，把 a 或 b 的首个非零系数化成 1。
    for i in (1, 2):
        if eq[i] != ZERO:
            return tuple(div(x, eq[i]) for x in eq)
    return None


def branches(poly):
    # 任一非零项必须与某个异号项同指数。任选绝对值最大的一项。
    term = max(poly, key=lambda k: abs(poly[k]))
    result = set()
    for x, w in poly.items():
        if w * poly[term] < 0:
            line = normalized(minus(x, term))
            if line is not None:
                result.add(line)
    return result


def impose(poly, line):
    # 消掉一元，合并所有指数相同的项。
    i = 1 if line[1] != ZERO else 2
    assert line[i] == ONE
    result = Counter()
    for x, w in poly.items():
        result[minus(x, scale(line, x[i]))] += w
    return {k: v for k, v in result.items() if v}


def classify(poly):
    assert poly
    lines, points = set(), set()
    for first in branches(poly):
        one_variable = impose(poly, first)
        if not one_variable:
            lines.add(first)
            continue
        for second in branches(one_variable):
            if impose(one_variable, second):
                continue
            if first[1] != ZERO:
                assert second[1] == ZERO and second[2] == ONE
                b = neg(second[0])
                a = neg(add(first[0], mul(first[2], b)))
            else:
                assert second[1] == ONE and second[2] == ZERO
                b, a = neg(first[0]), neg(second[0])
            points.add((a, b))
    points = {
        (a, b)
        for a, b in points
        if all(add(add(c, mul(x, a)), mul(y, b)) != ZERO for c, x, y in lines)
    }
    return lines, points


def exclude(q, a, b):
    # 用低层五个实际运动的平移直接计算矩系数。
    u = ROOTS[q]
    d = div(add(add(a, neg(b)), ONE), times(2, u))
    r = div(neg(add(add(a, b), ONE)), (2, 0))
    c = e = g = j = ZERO
    for h, t in [(ONE, ZERO), (R, ZERO), (S, ONE), (u, a), (neg(u), b)]:
        v = add(t, neg(mul(h, d)))
        c = add(c, mul(h, v))
        e = add(e, mul(h, bar(v)))
        g = add(g, mul(mul(h, h), bar(v)))
        j = add(j, mul(h, mul(v, bar(v))))
    assert c == add(S, neg(u))
    if u == S:
        assert j != mul(r, e)
        assert add(times(5, j), times(2, mul(r, e))) != ZERO
    else:
        assert u == ONE
        w0 = add(times(5, add(times(2, j), neg(mul(g, c)))), times(4, mul(r, e)))
        w2 = times(4, add(add(j, neg(mul(bar(r), c))), neg(mul(r, e))))
        assert w0 != ZERO and w2 != ZERO


def check():
    if not __debug__:
        raise RuntimeError("复算需要保持断言开启")
    for q in (0, 2):
        selected = set()
        for high in (False, True):
            poly = make(q, high)
            lines, points = classify(poly)
            print(q, "high" if high else "low", len(poly), len(lines), len(points))
            expected = {(S, ONE, ZERO)} if not high else set()
            if q == 2:
                expected = {(ZERO, ONE, ZERO)}
            assert lines == expected
            selected.update(points)
        for a, b in selected:
            exclude(q, a, b)
        assert len(selected) == (13 if q == 0 else 8)
        print(q, "excluded", len(selected))


if __name__ == "__main__":
    check()
