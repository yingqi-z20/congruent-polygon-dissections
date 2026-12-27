"""正七边形反射伙伴，84 至 2940 阶旋转群的逐项复核。详见 more.zh.md。"""

import subprocess
import sys
from collections import Counter
from functools import lru_cache
from math import gcd, prod
from pathlib import Path

from verify_m42 import Operator, normal_form, ratios, systems
from flint import nmod_poly

TOP = 2940
X = nmod_poly([0, 1], 5)


@lru_cache(None)
def phi(m):
    return sum(gcd(j, m) == 1 for j in range(m))


@lru_cache(None)
def divisors(m):
    return [k for k in range(1, m+1) if m % k == 0]


@lru_cache(None)
def cyclo(m):
    """Phi_m(32)，用于精确判定至多 17 项的单位根和为零。"""
    a, b = divmod(32**m-1, prod(cyclo(k) for k in divisors(m) if k < m))
    assert b == 0 and a > 1
    return a


def spectrum(m, job):
    """计算复数核维数、长度矩与距离矩相容性、增广时的秩增量。"""
    a, b, c, beta = job
    singular = {}
    nullity = loss = 0
    odd = False
    bad = []
    for k in divisors(m):
        modulus = cyclo(k)

        def x(i):
            return pow(32, i % k, modulus)

        def pair(i):
            return x(i)+x(-i)

        det = pair(a)+pair(b)+pair(a-b)
        det += 1-pair(c) if beta else 3+pair(c)+pair(c-a)+pair(c-b)
        if det % modulus:
            continue
        left = (1+x(a)+x(b)+(0 if beta else x(c))) % modulus
        right = (1+x(-c) if beta else 1) % modulus
        singular[k] = 1+(left == 0)
        nullity += phi(k)*singular[k]
        odd |= bool((m//k) % 2)
        if (m//k) % 7 == 0 and (left != right or not left):
            loss += phi(k)
            bad.append(m//k)

    compatible = not any(j % 2 or not odd for j in bad)
    if bad:
        for j in range(0, m, 14):
            if gcd(m, j) in bad and all(m//gcd(m, j+h) not in singular for h in (-1, 1)):
                compatible = False
                break
    return nullity, compatible, loss, singular


def rank_defect(m, job):
    """原角度矩阵在特征 5 的核维数，包括 5 整除 m 的情形。"""
    a, b, c, beta = job

    def left(sign):
        return 1+X**(sign*a % m)+X**(sign*b % m)+(0 if beta else X**(sign*c % m))

    def right(sign):
        return 1+X**(sign*c % m) if beta else X**0

    e, f, g, h = left(1), right(1), right(-1), left(-1)
    d = e.gcd(f).gcd(g).gcd(h)
    det = e*h-f*g
    p = X**m-1
    assert det % d == 0
    return d.gcd(p).degree()+(det//d).gcd(p).degree()


def offset_real(m, k):
    """假设 e 为非零实数，检查压缩后模 5 下界导致的矛盾。"""
    q = m//6
    f = 1+X**q+X**(m-q)+X**k+X**((-k) % m)
    d = f.gcd(X**m-1).degree()
    assert q+d < 5*phi(m)//6, (m, k, d)


def offset_nonreal(m, k, modes, lower):
    """假设 e 非实，依次尝试两步间距、附加一步和增广的二阶矩阵。"""
    q = m//6
    base = {j for j in range(m) if j % 6 in (1, 5)}
    assert base <= modes
    extra = modes-base
    assert all(j % 6 in (2, 4) and 4*j*k % m == 0 and 2*j*k % m != 0
               for j in extra)
    limit = len(modes)-lower
    if q-1 > limit:
        return "M2"
    if q-1+sum(j % 6 == 4 for j in extra) > limit:
        return "M1"
    regular = [j for j in range(1, m, 6)
               if (j+1) % m not in modes and (j-3) % m not in modes]
    p = len(regular)
    augmented = [j for j in regular if j % 7 == 0]
    assert p-1+2*(len(augmented)-2) > limit, (m, k, p, augmented)
    assert 2*p-5 > limit
    assert phi(m//gcd(8*k, m)) > 6
    return "MA"


def images(m, job):
    a, b, c, beta = job
    for u in range(1, m):
        if gcd(u, m) != 1:
            continue
        x, y, z = u*a % m, u*b % m, u*c % m
        if beta:
            yield tuple(sorted([x, y]))+(z, 1)
        else:
            yield tuple(sorted([x, y, z]))+(0,)


def exceptional_84(job, modes):
    """只剩两个单位群轨道。这里对所有复角度分别使用 224 位球算术。"""
    assert len(modes) == 20
    cases = {min(item, tuple(sorted((-x % 84 for x in item[:3])))+(0,))
             for item in images(84, job)}
    for item in sorted(cases):
        board, _, n = normal_form(item, 84, sorted(modes))
        assert n == 5
        count = 0
        for _, equations in systems(board):
            assert ratios(n, 4, equations, require_full=True) == []
            count += 1
        assert count == 52
        Operator.term.cache_clear()
    return len(cases)


def verify_case(m, job, results):
    a, b, c, beta = job
    assert 0 <= a <= b < m and 0 <= c < m and beta in (0, 1)
    assert gcd(m, a, b, c) == 1
    lower = 2*phi(m)//3
    nullity, compatible, loss, singular = spectrum(m, job)
    # 原型额外含五阶旋转对称时的独立检验，不假设母图伙伴或边界矩。
    if m % 5:
        assert nullity < 4*lower, (m, job, nullity)
    if nullity-loss < lower or not compatible or rank_defect(m, job) < 5*phi(m)//6:
        results["filtered"] += 1
        return
    assert all(v == 1 for v in singular.values())
    modes = {j for j in range(m) if m//gcd(m, j) in singular}
    assert len(modes) == nullity
    q = m//6
    if not beta:
        for k in (a, b, c):
            if {a, b, c} != {k, (k+q) % m, (k-q) % m}:
                continue
            assert gcd(k, q) == 1
            assert 7 not in modes and 21 not in modes and {8, 22} <= modes
            offset_real(m, k)
            results["D"] += 1
            return
    if beta and {a, b} == {(-c-q) % m, (-c+q) % m}:
        k = -c % m
        assert gcd(k, q) == 1
        offset_real(m, k)
        results[offset_nonreal(m, k, modes, lower)] += 1
        return
    assert not beta
    h = m//gcd(m, a-b, b-c)
    if h == 9:
        assert len({0, (a-b)//(m//9) % 3, (c-b)//(m//9) % 3}) == 3
        assert lower > 18 and nullity == 2*(m//9)
        results["h9"] += 1
        return
    assert m == 84 and h == 21, (m, job, singular)
    results["h21"] += 1
    results["angles84"] += exceptional_84(job, modes)


def verify(binary, angles_file=None):
    text = subprocess.check_output([binary, str(TOP)], text=True)
    expected = 84
    results = Counter()
    count = 0
    for row in text.splitlines():
        if row == f"{expected} done":
            # 若原型有超出 m 的素数幂阶对称，用下列两条下界约束新素因子。
            m = expected
            assert 2*phi(m)*9 > 3*m
            assert 2*phi(m)*10 > 3*m
            expected += 42
            continue
        m, *job = map(int, row.split())
        assert m == expected and len(job) == 4
        verify_case(m, tuple(job), results)
        count += 1
    assert expected == TOP+42 and count == 3767
    if angles_file is not None:
        Path(angles_file).write_text(text, encoding='ascii')
    print(f"m=84..{TOP}, step=42, orbits={count}")
    print(dict(sorted(results.items())))


if __name__ == "__main__":
    if len(sys.argv) not in (2, 3):
        raise SystemExit("python3 verify_more.py /tmp/verify_angles [more_angles.txt]")
    verify(*sys.argv[1:])
