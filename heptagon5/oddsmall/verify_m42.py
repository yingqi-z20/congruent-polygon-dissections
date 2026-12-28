"""正七边形五等分，实际旋转群阶 42 且有母图反射伙伴。

使用 python-flint 的 Arb 实球与复球算术。NumPy 和 SciPy 只用于选择
有希望可逆的子矩阵，所有判定都使用整数或严格的区间。运行方式见 m42.zh.md。
"""

import os
import subprocess
import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, gcd
from pathlib import Path

for setting in ("OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[setting] = "1"

import numpy as np
from scipy.linalg import qr
from flint import acb, arb, arb_mat, ctx, fmpq

if not __debug__:
    raise RuntimeError("请启用 Python 断言")
ctx.prec = 224
ctx.threads = 1
I = acb(0, 1)


def root_codes():
    """按 Phi_42 取余，再将系数按 128 进制编码。"""
    phi = [1, 1, 0, -1, -1, 0, 1, 0, -1, -1, 0, 1]
    result = []
    a = [1] + [0] * 11
    for _ in range(42):
        assert max(map(abs, a)) <= 2
        result.append(sum(x * 128**j for j, x in enumerate(a)))
        a = [x - a[-1] * y for x, y in zip([0] + a[:-1], phi)]
    assert a == [1] + [0] * 11
    return result


CODES = root_codes()


def spectrum(direct, reverse):
    da = [x - y for x in direct for y in direct]
    db = [x - y for x in reverse for y in reverse]
    odd = False
    nullity = 0
    bad = []
    # 每种字符阶只算一个代表。第二列是共轭字符数。
    for j, weight in [(1, 12), (2, 12), (3, 6), (6, 6),
                      (7, 2), (14, 2), (21, 1), (42, 1)]:
        if (sum(CODES[j*x % 42] for x in da)
                != sum(CODES[j*x % 42] for x in db)):
            continue
        a = sum(CODES[j*x % 42] for x in direct)
        b = sum(CODES[-j*x % 42] for x in reverse)
        nullity += weight * (1 + (a == 0))
        odd |= bool(j % 2)
        if j % 7 == 0 and (a != b or not a):
            bad.append(j)
    return nullity, odd, bad


def compatible(direct, reverse):
    nullity, odd, bad = spectrum(direct, reverse)
    return nullity >= 8 and all(odd and j % 2 == 0 for j in bad)


def symmetry_check():
    """容许原型有额外的旋转对称。这里不假定几何伙伴。"""
    for g, expected in [(1, 28), (2, 14), (3, 0), (7, 4)]:
        maximum = 0
        angles = range(0, 42, g)
        for beta in (0, 1):
            for left in combinations_with_replacement(angles, 3-beta):
                for right in combinations_with_replacement(angles, beta):
                    if gcd(42, *left, *right) != g:
                        continue
                    nullity = spectrum((0,)+left, (0,)+right)[0]
                    assert nullity % g == 0
                    maximum = max(maximum, nullity // g)
        assert maximum == expected


def jobs():
    for beta in (0, 1):
        for left in combinations_with_replacement(range(42), 3 - beta):
            for right in combinations_with_replacement(range(42), beta):
                if gcd(42, *left, *right) != 1:
                    continue
                opposite = tuple(tuple(sorted(-x % 42 for x in group))
                                 for group in (left, right))
                if (left, right) > opposite:
                    continue
                a = (0,) + left
                b = (0,) + right
                if not beta and any((j+14) % 42 in a and (j+28) % 42 in a
                                    for j in a):
                    continue  # 已由定理 8 排除
                if compatible(a, b):
                    yield left + right + (beta,)


def singular_modes(angles, flipped):
    a = [x for x, t in zip(angles, flipped) if not t]
    b = [x for x, t in zip(angles, flipped) if t]

    def norm(j, terms):
        return sum(CODES[j*(x-y) % 42] for x in terms for y in terms)

    return [j for j in range(42) if norm(j, a) == norm(j, b)]


class Poly:
    """用重复下标的有序元组表示单项式，系数使用 Arb 或 Acb。"""

    def __init__(self, x=0):
        if isinstance(x, dict):
            self.terms = x
        elif isinstance(x, Poly):
            self.terms = x.terms
        else:
            self.terms = {(): acb(x)}

    def __add__(self, other):
        data = self.terms.copy()
        for k, v in Poly(other).terms.items():
            data[k] = data.get(k, 0) + v
        return Poly(data)

    def __neg__(self):
        return Poly({k: -v for k, v in self.terms.items()})

    def __sub__(self, other):
        return self + (-Poly(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        result = {}
        right = Poly(other).terms
        for k, v in self.terms.items():
            for h, w in right.items():
                s = tuple(sorted(k + h))
                result[s] = result.get(s, 0) + v*w
        return Poly(result)

    def __truediv__(self, scalar):
        return self * (acb(1)/scalar)

    __radd__ = __add__
    __rmul__ = __mul__

    def real(self):
        return Poly({k: z.real for k, z in self.terms.items()})

    def imag(self):
        return Poly({k: z.imag for k, z in self.terms.items()})

    def constant(self):
        return self.terms[()].real

    def evaluate(self, x):
        total = arb(0)
        for indices, v in self.terms.items():
            value = v.real
            for j in indices:
                value = value * x[j]
            total += value
        assert total.is_finite()
        return total


def variables(n):
    return [Poly({(j,): acb(1)}) for j in range(n)]


def dot(row, vector):
    return sum((a*b for a, b in zip(row, vector)), Poly({}))


def apply(matrix, vector):
    return [dot(row, vector) for row in matrix]


def constant_matrix(matrix):
    return [[entry.constant() for entry in row] for row in matrix]


def kernel(matrix):
    row = max(constant_matrix(matrix), key=lambda r: sum(abs(float(x)) for x in r))
    assert any(abs(x) > 0 for x in row)
    return [row[1], -row[0]]


def invert(matrix):
    (a, b), (c, d) = constant_matrix(matrix)
    det = a*d - b*c
    assert abs(det) > 0
    return [[d/det, -b/det], [-c/det, a/det]]


@lru_cache(None)
def zeta(k, order=42):
    q = fmpq(2*(k % order), order)
    return acb(arb.cos_pi_fmpq(q), arb.sin_pi_fmpq(q))


class Operator:
    def __init__(self, angles, flipped, shifts, order=42, known_modes=None):
        self.order = order
        self.angles = angles
        self.flipped = flipped
        self.shifts = shifts
        assert order == 42 or known_modes is not None
        self.s = singular_modes(angles, flipped) if known_modes is None else known_modes
        self.matrix = [self.term(j, 0) for j in range(order)]
        self.left = {j: kernel(list(zip(*self.matrix[j]))) for j in self.s}
        self.right = {j: kernel(self.matrix[j]) for j in self.s}
        self.inv = {j: invert(m) for j, m in enumerate(self.matrix)
                    if j not in self.s}

    @lru_cache(None)
    def term(self, j, p, q=0):
        # 对 monomial X^z=e^(s*z+t*conj(z))，提取 s^p t^q。
        a = b = Poly(0)
        for angle, flip, (x, y) in zip(self.angles, self.flipped, self.shifts):
            c = Poly(zeta(j*angle, self.order))
            for _ in range(p):
                c = c * (x + y*I)
            for _ in range(q):
                c = c * (x - y*I)
            if flip:
                b += c
            else:
                a += c
        d = factorial(p)*factorial(q)
        return [[(a+b).real()/d, (b-a).imag()/d],
                [(a+b).imag()/d, (a-b).real()/d]]

    def path(self, j, start):
        """从一个 Fourier 模式沿正向依次消去，直到下一奇异模式。"""
        x = [start]
        for h in range(1, self.order+1):
            k = (j+h) % self.order
            v = [Poly({}), Poly({})]
            for l in range(h):
                u = apply(self.term(j+l, h-l), x[l])
                v = [p+q for p, q in zip(v, u)]
            if k in self.s:
                return h, dot(self.left[k], v)
            x.append([-w for w in apply(self.inv[k], v)])
        raise AssertionError("没有奇异模式")

    def moments(self):
        for j in [0, *range(7, self.order, 14)]:
            if j in self.s:
                continue
            start = [row[0] for row in self.inv[j]]
            d, f = self.path(j, start)
            if d < 7:
                yield d, f

    def inverse_part(self, j):
        if j not in self.s:
            return self.inv[j]
        a = constant_matrix(self.matrix[j])
        r, c = max(product(range(2), repeat=2),
                   key=lambda q: abs(float(a[q[0]][q[1]])))
        assert abs(a[r][c]) > 0
        return [[arb(int(i == c and h == r)) / a[r][c] for h in range(2)]
                for i in range(2)]

    def effective(self, j, degree):
        """Schur 补在 X^z=e^(s*(z+conj(z))) 下的指定阶系数。"""
        v = [{j: self.right[j]}]
        for h in range(1, degree+1):
            out = {}
            for d in range(1, h+1):
                for p in range(d+1):
                    q = d - p
                    for k, w in v[h-d].items():
                        t = (k+p-q) % self.order
                        u = apply(self.term(k, p, q), w)
                        if t in out:
                            u = [a+b for a, b in zip(u, out[t])]
                        out[t] = u
            if h == degree:
                return {k: dot(self.left[k], w) for k, w in out.items()
                        if k in self.s}
            v.append({k: [-x for x in apply(self.inverse_part(k), w)]
                      for k, w in out.items()})
        raise AssertionError("阶数须为正整数")


def normal_form(job, order=42, known_modes=None):
    a, b, c, beta = job
    p = variables(6)
    board = Operator([0, 0, a, b, c], [0, 1, 0, 0, beta],
                     [(Poly(), Poly()), (Poly(), Poly()),
                      (p[0], p[1]), (p[2], p[3]),
                      (p[4], -p[5] if beta else p[5])], order, known_modes)
    equations = [g for d, g in board.moments() if d == 1]
    assert len(equations) in (1, 2)

    def matrix(indices):
        return arb_mat([[g.terms.get((j,), acb(0)).real for j in indices]
                        for g in equations])

    pivot = max(combinations(range(6), len(equations)),
                key=lambda j: abs(float(matrix(j).det())))
    free = [i for i in range(6) if i not in pivot]
    assert abs(matrix(pivot).det()) > 0
    transform = matrix(pivot).solve(-matrix(free))
    z = list(p)
    for i, k in enumerate(free):
        z[k] = p[i]
    for i, k in enumerate(pivot):
        z[k] = sum(p[h]*transform[i, h] for h in range(len(free)))
    board.shifts[2:] = [(z[0], z[1]), (z[2], z[3]),
                        (z[4], -z[5] if beta else z[5])]
    board.term.cache_clear()
    return board, z, len(free)


def systems(board):
    """枚举一阶项的零位和二阶项各块的秩上界。"""
    m = board.order
    assert m in (42, 84)
    required = [g for d, g in board.moments() if 1 < d <= 4]
    modes = board.s
    hessian = {j: board.effective(j, 2) for j in modes}
    adjacent = [j for j in modes if (j+1) % m in modes]
    pairs = [(j, (j+2) % m) for j in modes if (j+2) % m in modes]
    singles = [(j,) for j in modes if all(j not in pair for pair in pairs)]
    assert sorted(k for block in pairs+singles for k in block) == modes
    assert len(adjacent) in (0, 2)
    assert not adjacent or ((sum(adjacent)+1) % m == 0
                            and len(set(adjacent + [(j+1) % m for j in adjacent])) == 4)
    blocks = []
    for block in pairs + singles:
        other = tuple(-j % m for j in reversed(block))
        assert other in pairs + singles
        if block <= other:
            blocks.append((1 if block == other else 2, block))

    for active in product([0, 1], repeat=len(adjacent)):
        rows = set(modes)
        cols = set(modes)
        equations = required.copy()
        for j, nonzero in zip(adjacent, active):
            if nonzero:
                cols -= {j, -j % m}
                rows -= {(j+1) % m, (-j-1) % m}
            else:
                equations.append(board.effective(j, 1)[(j+1) % m])

        choices = []
        self_pair = None
        for weight, block in blocks:
            r = [j for j in block if j in rows]
            c = [j for j in block if j in cols]
            cap = min(len(r), len(c))
            if cap == 0:
                continue
            entries = [hessian[j][k] for j in c for k in r]
            options = [(0, entries)]
            if cap == 2:
                a, b, c0, d = entries
                options.append((weight, [a*d-b*c0]))
            options.append((weight*cap, []))
            choices.append(options)
            if weight == 1:
                assert self_pair is None and cap == 2
                self_pair = block
        assert (self_pair is not None) == (m == 42)
        limit = len(modes) - (8 if m == 42 else 16) - 2*sum(active)
        assert 0 <= limit <= sum(group[-1][0] for group in choices)
        for candidate in product(*choices):
            if sum(k for k, _ in candidate) != limit:
                continue
            terms = equations + [g for _, group in candidate for g in group]
            signature = ("".join(map(str, active)) + "-"
                         + "".join(str(k) for k, _ in candidate))
            if len(modes) == 14 and signature == "-2220":
                assert self_pair == blocks[-1][1] and len(pairs) == 7
                # 只有此情形需要第四阶，理由见正文。
                j, k = self_pair
                fourth = board.effective(j, 4)
                terms.extend([fourth[j], fourth[k]])
            yield signature, terms


def monomials(n, d):
    return list(combinations_with_replacement(range(n), d))


def macaulay(n, degree, forms):
    """所有乘至指定次数的齐次方程，列按单项式排列。"""
    index = {s: i for i, s in enumerate(monomials(n, degree))}
    matrix = []
    for f in forms:
        # 区间包含 0 时必须保留。仅删除严格退化为 {0} 的系数。
        terms = [(k, z.real) for k, z in f.terms.items() if not z.is_zero()]
        if not terms:
            continue
        d = len(terms[0][0])
        assert d > 0 and all(len(k) == d for k, _ in terms)
        if d > degree:
            continue
        for u in monomials(n, degree-d):
            row = [arb(0)] * len(index)
            for k, v in terms:
                row[index[tuple(sorted(k+u))]] = v
            matrix.append(row)
    return index, matrix


def approx(matrix):
    return np.array([[float(x) for x in row] for row in matrix])


def independent(matrix):
    # 只猜测一组列。选错时后续区间求逆会报错，或得到更大的允许集。
    _, r, permutation = qr(matrix, pivoting=True, mode="economic")
    number = sum(abs(r[i, i]) > 1e-8 for i in range(min(matrix.shape)))
    return list(permutation[:number])


def roots(polynomial):
    """有限个闭实区间，覆盖一切实根。容许重根及伪根。"""
    a = polynomial.coeffs()
    assert all(x.is_finite() for x in a) and a[-1] == 1
    n = len(a)-1
    bound = 1
    while not all(arb(bound) > 1+abs(x) for x in a[:-1]):
        bound *= 2
        assert bound < (1 << 40)
    result = []

    def search(m, h):
        b = [sum(a[j]*comb(j, k)*m**(j-k) for j in range(k, n+1))
             for k in range(n+1)]
        if abs(b[0]) > sum(abs(b[k])*h**k for k in range(1, n+1)):
            return
        if h < arb(2)**-24:
            if result and result[-1][1] >= m-h:
                result[-1][1] = m+h
            else:
                result.append([m-h, m+h])
            return
        search(m-h/2, h/2)
        search(m+h/2, h/2)

    search(arb(0), arb(bound))
    return [arb((l+r)/2, (r-l)/2) for l, r in result]


def ratios(n, degree, forms, *, require_full=False):
    """消去总尺度。返回 None 表示本次数未能完成消元。"""
    index, matrix = macaulay(n, degree, forms)
    approx_matrix = approx(matrix)
    rows = independent(approx_matrix.T)
    pivots = independent(approx_matrix[rows, :])
    if len(pivots) != len(rows):
        return None
    free = [k for k in range(len(index)) if k not in pivots]
    size = len(free)
    if require_full:
        assert size == 0
    if size > 16:
        return None
    a = arb_mat([[matrix[i][j] for j in pivots] for i in rows])
    assert abs(a.det()) > 0
    if not size:
        return []
    b = arb_mat([[-matrix[i][j] for j in free] for i in rows])
    t = a.solve(b)
    null = [None]*len(index)
    for h, j in enumerate(free):
        null[j] = [arb(int(i == h)) for i in range(size)]
    for h, j in enumerate(pivots):
        null[j] = [t[h, i] for i in range(size)]
    blocks = [[null[index[tuple(sorted(u+(j,)))]]
               for u in monomials(n, degree-1)] for j in range(n)]

    for anchor, block in enumerate(blocks):
        ids = independent(approx(block).T)
        if len(ids) == size:
            break
    else:
        return None
    k = arb_mat([block[i] for i in ids])
    assert abs(k.det()) > 0
    candidates = []
    for j, block in enumerate(blocks):
        if j == anchor:
            candidates.append([arb(1)])
            continue
        w = arb_mat([block[i] for i in ids])
        candidates.append(roots(k.solve(w).charpoly()))
    return [v for v in product(*candidates) if all(0 in g.evaluate(v) for g in forms)]


def check_mixed(k):
    """两种保向角度相差 120 度，第三份为中间角度的镜像。"""
    x, y, z = variables(3)
    checked = 0
    for j in range(5, 42, 6):
        for sign in (-1, 1):
            angle = fmpq(-k*j, 42)
            a = acb(arb.cos_pi_fmpq(angle), arb.sin_pi_fmpq(angle))*I*sign
            assert abs(a-1) > 0
            slope = (I*(a+1)/(a-1)).real
            board = Operator([-k, k, -7, 7, 0], [0, 1, 0, 0, 1],
                             [(-y, -z), (-y, z), (Poly(), x), (Poly(), x),
                              (x*slope, -2*x)])
            assert board.s == [h for h in range(42) if h % 6 in (1, 5)]
            equations = []
            for h in range(1, 42, 6):
                d, gap = board.path(h, board.right[h])
                assert d == 4
                # 本文证明 x=0 时所有四次式恒为零。除去共同因子 x。
                cubic = {}
                for indices, value in gap.terms.items():
                    if value.is_zero():
                        continue
                    if 0 not in indices:
                        assert 0 in value.real
                    else:
                        assert len(indices) == 4 and indices[0] == 0
                        cubic[indices[1:]] = value
                equations.append(Poly(cubic))
            assert ratios(3, 4, equations, require_full=True) == []
            checked += 1
    assert checked == 14


def direct_ap(a, b, c):
    return any({a, b, c} == {(k-7) % 42, k, (k+7) % 42} for k in (a, b, c))


def integer_bounds(ball):
    s = ball * (1 << 30)
    lo = int(s.lower().floor().unique_fmpz())
    hi = int(s.upper().ceil().unique_fmpz())
    assert lo <= hi and arb(lo-1) <= s and arb(hi+1) >= s
    return lo-1, hi+1


def solve_job(job):
    a, b, c, beta = job
    operator, translations, n = normal_form(job)
    assert len(operator.s) in (12, 14, 16)
    if not beta and direct_ap(a, b, c):
        assert operator.s == [j for j in range(42) if j % 6 in (2, 4)]
        assert all(j not in operator.s for j in (7, 21))
        return "direct", 0, []
    if beta and {a, b} == {(-c-7) % 42, (-c+7) % 42}:
        check_mixed(-c % 42)
        return "mixed", 0, []

    # 原点总是单独送检，因比例消元只覆盖非零向量。
    records = {(0,)*12}
    total = 0
    for signature, forms in systems(operator):
        degree = 6 if signature in ("-2220", "11-2020") else 4
        while True:
            assert degree <= 7, (job, signature)
            values = ratios(n, degree, forms)
            if values is not None:
                break
            degree += 1
        for v in values:
            record = tuple(x for f in translations for x in integer_bounds(f.evaluate(v)))
            records.add(record)
        total += 1
    assert total > 0
    return f"modes{len(operator.s)}", total, sorted(records)


def verify(executable, bounds_file=None):
    symmetry_check()
    cases = list(jobs())
    assert len(cases) == 84
    stats = Counter()
    groups = []
    for i, job in enumerate(cases):
        name, systems_count, records = solve_job(job)
        Operator.term.cache_clear()
        stats[name] += 1
        stats["systems"] += systems_count
        stats["lines"] += len(records)
        print(i, job, name, systems_count, len(records), flush=True)
        if records:
            groups.append((job, records))
    data = [str(len(groups))]
    for job, records in groups:
        data.append(" ".join(map(str, job+(len(records),))))
        data.extend(" ".join(map(str, row)) for row in records)
    text = "\n".join(data)+"\n"
    subprocess.run([executable], input=text, text=True, check=True)
    if bounds_file is not None:
        Path(bounds_file).write_text(text, encoding="ascii")
    print("checked", len(cases), dict(stats))


if __name__ == "__main__":
    if len(sys.argv) not in (2, 3):
        raise SystemExit("python3 verify_m42.py /tmp/verify_lines [m42_lines.txt]")
    verify(*sys.argv[1:])
