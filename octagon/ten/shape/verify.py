"""正八边形十等分的纵移形状检查。需要 Python 3.9+ 和支持 C++17 的编译器。"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path
from subprocess import run, PIPE
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("请保留断言")

HERE = Path(__file__).resolve().parent
REP = {
    6: ((0, 0), (3, 0), (0, 2), (-2, 2), (3, -1)),
    11: ((0, 0), (1, 0), (2, 11), (1, 6), (0, -4)),
    13: ((0, 0), (1, 0), (3, 13), (3, 12), (-1, -8)),
}
EXPECTED = (1417217829, 1288340784, 239605530, 182897217, 174896814, 588, 24)


def minus(a, b):
    return a[0] - b[0], a[1] - b[1]


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def cross(a, b, c):
    return det(minus(b, a), minus(c, a))


def equivalent(A, B):
    # 核对一个具体的整仿射变换，不使用浮点坐标或散列标识。
    p, q = minus(A[1], A[0]), minus(A[2], A[0])
    d = det(p, q)
    assert d
    for P in permutations(B):
        u, v = minus(P[1], P[0]), minus(P[2], P[0])
        if abs(det(u, v)) != abs(d):
            continue

        def image(x):
            return tuple(det(x, q)*a + det(p, x)*b for a, b in zip(u, v))

        if any(v % d for x in [(1, 0), (0, 1)] for v in image(x)):
            continue
        if all(image(minus(a, A[0])) == tuple(d*x for x in minus(b, P[0]))
               for a, b in zip(A, P)):
            return True
    return False


def hull(A):
    points = sorted(set(A))

    def chain(seq):
        stack = []
        for p in seq:
            while len(stack) >= 2 and cross(stack[-2], stack[-1], p) <= 0:
                stack.pop()
            stack.append(p)
        return stack[:-1]

    return chain(points) + chain(reversed(points))


def area2(P):
    return sum(det(u, v) for u, v in zip(P, P[1:] + P[:1]))


def required(A):
    P = hull(A)
    D = area2(hull(minus(a, b) for a in A for b in A)) - 2*area2(P)
    assert D % 2 == 0
    answer = D//2
    for a, b in zip(P, P[1:] + P[:1]):
        u, v = minus(b, a)
        p = gcd(u, v)
        heights = [cross(a, b, x)//p for x in A]
        h = max(heights)
        if heights.count(0) == heights.count(h) == 2:
            c, d = [x for x, t in zip(A, heights) if t == h]
            q = gcd(*minus(c, d))
            t, = [r for r in heights if r != 0 and r != h]
            common = sum((q*i-p) % (2*p) == 0 for i in range(1, 2*p, 2))
            answer -= common*min(t, h-t)
    return answer


def torsion_points(A):
    # 用不同分母的相位对组成集合。多种配对得到同一字符只算一次。
    points = set()
    for x, y in product(range(5), repeat=2):
        if len({(a*x+b*y) % 5 for a, b in A}) == 5:
            points.add((Fraction(x, 5), Fraction(y, 5)))
    assert len(points) == 4
    upper = 4
    for i, j in combinations(range(5), 2):
        k, l, m = [a for a in range(5) if a not in (i, j)]
        p, q, r = minus(A[i], A[j]), minus(A[l], A[k]), minus(A[m], A[k])
        e = gcd(det(p, q), det(q, r), det(r, p))
        if not e:
            continue
        # 指标为 e 的子格上的相位分母至多为 6，故试 6e 次根。
        n = 6*e
        for x, y in product(range(n), repeat=2):
            a, b, c = [(u*x+v*y) % n for u, v in (p, q, r)]
            if a == 3*e and {b, c} == {2*e, 4*e}:
                points.add((Fraction(x, n), Fraction(y, n)))
                upper += 1
    return upper, len(points)


def verify():
    with TemporaryDirectory() as work:
        exe = Path(work)/"scan"
        run(["c++", "-O3", "-std=c++17", str(HERE/"scan.cpp"), "-o", str(exe)],
            check=True)
        completed = run([str(exe)], stdout=PIPE, stderr=PIPE, text=True, check=True)
    counts = tuple(map(int, completed.stderr.split()))
    assert counts == EXPECTED
    print("scan counts", *counts)
    records = Counter()
    for line in completed.stdout.splitlines():
        M, upper, need, *z = map(int, line.split())
        assert len(z) == 10
        A = tuple(zip(z[::2], z[1::2]))
        assert M == max(abs(cross(*t)) for t in combinations(A, 3))
        assert equivalent(A, REP[M])
        assert 2*need == required(A)
        bound, distinct = torsion_points(A)
        assert 2*upper == bound
        records[M, 2*need, bound, distinct] += 1
    assert records == {(6, 16, 16, 16): 12, (11, 22, 22, 20): 6,
                       (13, 28, 32, 28): 6}
    for (M, total, bound, actual), n in sorted(records.items()):
        print("M", M, "required", total, "with repeats", bound,
              "distinct", actual, "rows", n)
    print("unpaired candidates", sorted({m for m, n, _, d in records if n == d}))


if __name__ == "__main__":
    verify()
