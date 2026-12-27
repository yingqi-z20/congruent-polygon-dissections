"""定理 37。验证退化角度附近全部支撑不等式的有理对偶证书。
默认只依赖 Python 标准库。可选 --derive 用 SciPy 重新生成权重。
"""

import sys
from fractions import Fraction as Q
from functools import cache
from pathlib import Path

from verify_constants import alternating, check_pi


if not __debug__:
    raise RuntimeError("请启用断言")

U = 10**10
W = 10**7
LOG = Path(__file__).resolve().parent / 'certificates' / 'chord11_dual.txt'


@cache
def trig(k, j=0):
    """返回 U 倍 cos(kπ/11) 或 sin(kπ/11) 的整数近似，误差小于一。"""
    k %= 22
    if k > 11:
        return (-1 if j else 1)*trig(22-k, j)
    if k >= 6:
        return (1 if j else -1)*trig(11-k, j)
    a = Q("3.141592653589793")*k/11
    b = Q("3.141592653589794")*k/11
    if j == 0:
        a, b = b, a
    lo = alternating(a, j, 24)[0]*U
    hi = alternating(b, j, 24)[1]*U
    z = round(lo)
    assert z-1 < lo <= hi < z+1
    return z


# 三元组记 a、b、u 的系数，名义角度为 1、1、l。
# 第四个分量为负表示加角后再取共轭。
A = (1, 0, 0)
B = (0, -1, 0)
O = (0, 0, 0)
QX = (0, 0, 1)
STEPS = [A, B, O, QX]
MARKS = [
    [(2, 0, 0, -1), (0, -2, 0, -1)],
    [(2, 0, 0, -1), (0, -1, 0, 1)],
    [(1, 0, 0, 1), (0, -2, 0, -1)],
    [(1, -1, 0, -1)]
]


def conditions(m, l, choices):
    """每一行是左边线性函数的系数，附上控制误差的 f。"""
    out = [((-U, 0, 0, 0, 0, 0), 0), ((0, 0, 0, U, U, 0), 0)]

    def include(j, src, mark):
        e = mark[-1]
        for dst in STEPS:
            t = tuple(e*(mark[i]-src[i])+dst[i] for i in range(3))
            f = sum(map(abs, t))
            assert f <= 4
            k = e*j+t[0]+t[1]+l*t[2]
            for side in [1, -1]:
                n = 2*k+side
                u = 2*e*j+side
                x, y, z = (0, -trig(u), -e*trig(u, 1)) if src == QX else (trig(u), 0, 0)
                if dst == QX:
                    y += trig(n)
                    z += trig(n, 1)
                else:
                    x -= trig(n)
                out.append(((x, y, z, *(side*trig(1, 1)*i for i in t)), f))

    for i in range(m+1, 6):
        include(i, A, (0, 0, 0, 1))
        include(-i, B, (0, 0, 0, 1))
    for j, ch in choices:
        include(j, QX, (0, 0, 0, 1))
        for mark in MARKS[ch]:
            include(j, QX, mark)
    return list(dict.fromkeys(out))


def cases():
    for m in range(2, 5):
        for l in range(1, m):
            for i in range(3):
                for j in range(4):
                    yield m, l, [(m, i), (0, j)]
            if m == 2*l:
                continue
            if m == 3:
                indices = (2,) if l == 1 else (-1, 1)
            else:
                indices = (1, 2, 3)
            for r in indices:
                for a in range(3):
                    yield m, l, [(m, 3), (0, 3), (r, a)]


def derive():
    """提出非负权重。它们随后与原存档使用同一套精确检验。"""
    import numpy as np
    from scipy.optimize import linprog

    for case in cases():
        data = conditions(*case)
        mat = np.array([r for r, f in data], float)/U
        cost = np.array([f*(f+3)/2+1e-6 for r, f in data])
        for i in range(6):
            for sign in [-1, 1]:
                dual = linprog(cost, A_eq=mat.T, b_eq=np.eye(6)[i]*sign, options={'threads': 1})
                assert dual.success
                yield ' '.join(f'{j} {round(v*W)}' for j, v in enumerate(dual.x) if v > 0)


def verify(lines):
    check_pi()
    it = iter(lines)
    systems = count = largest = 0
    for case in cases():
        data = conditions(*case)
        systems += 1
        for i in range(6):
            for sign in [-1, 1]:
                count += 1
                residual = [0]*6
                residual[i] = -sign*U*W
                cost = 0
                values = list(map(int, next(it).split()))
                assert len(values) % 2 == 0 and values
                for idx, weight in zip(values[::2], values[1::2]):
                    assert 0 <= idx < len(data) and weight >= 0
                    row, f = data[idx]
                    for k in range(6):
                        residual[k] += weight*row[k]
                    # 角误差小于 9/1000，乘以 f(f+3)/2。另留 20/U 的三角函数误差。
                    cost += weight*(9*f*(f+3)*(U//2000)+20)
                cost += sum(map(abs, residual))
                assert cost < U*W, (case, i, sign, cost)
                largest = max(largest, cost)
    assert next(it, None) is None
    print(f'systems={systems} certificates={count} maximum={largest}/{U*W}')


if __name__ == '__main__':
    if len(sys.argv) > 1:
        assert sys.argv[1:] == ['--derive']
        result = list(derive())
        verify(result)
        LOG.write_text('\n'.join(result)+'\n')
    else:
        verify(LOG.read_text().splitlines())
