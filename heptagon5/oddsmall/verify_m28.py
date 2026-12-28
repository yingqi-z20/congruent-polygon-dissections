"""正七边形五等分中 m=28 情形的齐次二次型证书。

依赖 python-flint。所有运算在素域内进行。未读取搜索日志或外部输入。
"""

from itertools import combinations, combinations_with_replacement
from math import gcd, isqrt
from pathlib import Path
import sys
from flint import ctx, nmod_mat

if not __debug__:
    raise RuntimeError("请启用 Python 断言")
ctx.threads = 1

P = 1_000_000_009
assert all(P % j for j in range(2, isqrt(P) + 1))
assert (P - 1) % 28 == 0
for base in range(2, P):
    root = pow(base, (P - 1) // 28, P)
    if pow(root, 14, P) != 1 and pow(root, 4, P) != 1:
        break
assert len({pow(root, j, P) for j in range(28)}) == 28


def z(k):
    return pow(root, k % 28, P)


def dot(u, v):
    return sum(a * b for a, b in zip(u, v)) % P


def apply(matrix, v):
    return [dot(u, v) for u in matrix]


def adjugate(matrix):
    (a, b), (c, d) = matrix
    return ((d, -b), (-c, a)), (a * d - b * c) % P


def matrix(j, degree, x):
    """第 j 个 Fourier 分量上的 degree 阶导数，尚未除以阶乘。"""
    a, b, c, d, e, f = x
    imaginary = z(7)
    direct = (a + b * imaginary, a - b * imaginary)
    mirror_one = (c + d * imaginary, c - d * imaginary)
    mirror_two = (e + f * imaginary, e - f * imaginary)

    def diagonal(sign):
        k = j if sign == 0 else -j
        value = 1 + z(4 * k) if degree == 0 else 0
        return (value + z(12 * k) * pow(direct[sign], degree, P)) % P

    def off_diagonal(sign):
        k = j if sign == 0 else -j
        return (pow(mirror_one[sign], degree, P)
                + z(7 * k) * pow(mirror_two[sign], degree, P)) % P

    return ((diagonal(0), off_diagonal(0)),
            (off_diagonal(1), diagonal(1)))


def form(j, x):
    """二次型 K_j，乘入非零的中间行列式以免除法。"""
    start = matrix(j, 0, x)
    end = matrix(j + 2, 0, x)
    right = [start[0][1], -start[0][0]]
    left = [end[1][0], -end[0][0]]
    middle, determinant = adjugate(matrix(j + 1, 0, x))
    assert determinant != 0
    path = apply(matrix(j, 1, x), right)
    path = apply(middle, path)
    path = apply(matrix(j + 1, 1, x), path)
    return (determinant * dot(left, apply(matrix(j, 2, x), right))
            - 2 * dot(left, path)) % P


def monomials(degree):
    return list(combinations_with_replacement(range(6), degree))


def coefficients(j):
    def value(indices):
        return form(j, [int(k in indices) for k in range(6)])

    result = {}
    for a, b in monomials(2):
        v = value((a, b))
        if a != b:
            v -= value((a,)) + value((b,))
        result[(a, b)] = v % P
    return result


def check(rows_file=None):
    start = [j for j in range(28) if gcd(j, 28) == gcd(j + 2, 28) == 1]
    assert len(start) == 10
    index = {s: j for j, s in enumerate(monomials(7))}
    assert len(index) == 792
    rows = {}
    for j in start:
        rows[j] = []
        q = coefficients(j)
        for m in monomials(5):
            row = [0] * len(index)
            for pair, value in q.items():
                row[index[tuple(sorted(m + pair))]] = value
            rows[j].append(row)
    checked = 0
    summary = []
    for group in combinations(start, 6):
        matrix_rows = [v for j in group for v in rows[j]]
        assert len(matrix_rows) == 1512
        rank = nmod_mat(matrix_rows, P).rank()
        if rank != len(index):
            raise ArithmeticError((group, rank))
        checked += 1
        summary.append(' '.join(map(str, (*group, rank))))
    assert checked == 210
    if rows_file is not None:
        Path(rows_file).write_text('\n'.join(summary)+'\n', encoding='ascii')
    print(f"p={P} root={root}  groups={checked}  rank={len(index)} in every group")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit('python3 verify_m28.py [m28_ranks.txt]')
    check(*sys.argv[1:])
