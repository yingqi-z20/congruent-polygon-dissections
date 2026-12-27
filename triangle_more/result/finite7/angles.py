"""从 enumerate.cpp 输出中筛出还需作平移检验的角度分型。"""

import sys, math, collections, functools
from flint import fmpz_poly


def size(a):
    return sum(x * x for x in collections.Counter(a).values())


@functools.lru_cache(None)
def units(q):
    return [k for k in range(q) if math.gcd(k, q) == 1]


def gcdp(q, A, p):
    a = [-1] + [0] * (q - 1) + [1]
    b = [0] * q
    for x in A:
        b[x] += 1
    while True:
        while b and b[-1] % p == 0:
            b.pop()
        if not b:
            return len(a) - 1
        if len(b) == 1:
            return 0
        iv = pow(b[-1], -1, p)
        while len(a) >= len(b):
            k = a.pop() * iv % p
            if k:
                for j, v in enumerate(b[:-1]):
                    a[j + len(a) - len(b) + 1] = (
                        a[j + len(a) - len(b) + 1] - k * v
                    ) % p
        a, b = b, a


def num_7(q, R, X, p=7):
    return gcdp(3 * q, [(r * q + x * 3) % (3 * q) for r, x in zip(R, X)], p)


def num(q, R, X, p):
    return num_7(q, R, X, p)


def det_b(A):
    """循环卷积的行列式，奇数阶只保证绝对值。"""
    n = len(A)
    if n == 1:
        return A[0]
    if n % 2 == 0:
        b = [0] * (n // 2)
        for i, x in enumerate(A):
            if not x:
                continue
            for j in range(i % 2, n, 2):
                y = A[j]
                b[((i + j) // 2) % (n // 2)] += x * y * (1 - 2 * (i % 2))
        return det_b(b)
    a = [[A[(i - j) % n] for j in range(n)] for i in range(n)]
    piv = 1
    for t in range(n - 1):
        if not a[t][t]:
            for i in range(t + 1, n):
                if a[i][t]:
                    a[i], a[t] = a[t], a[i]
                    break
            else:
                return 0
        for i in range(t + 1, n):
            k = a[i][t]
            for j in range(t + 1, n):
                a[i][j] = (a[i][j] * a[t][t] - k * a[t][j]) // piv
        piv = a[t][t]
    return a[-1][-1]


@functools.lru_cache(None)
def getf(q, X):
    b = [0] * q
    for x in X:
        b[x] += 1
    q2 = q // 2
    T = abs(det_b(b))
    if not T:
        return 0, 0
    E = abs(det_b([b[x] + b[x + q2] for x in range(q2)]))
    return E, T // E


def factor(n):
    """枚举不同素因子。-1 只在剩余素因子都大于 300000 时返回。"""
    i = 2
    while i <= 300000 and i * i <= n:
        if n % i == 0:
            yield i
            while n % i == 0:
                n //= i
        i += 1 if i == 2 else 2
    if n > 1:
        if i * i > n:
            yield n
        else:
            yield -1


def passes2(q, R, X, F):
    """局部维数不等式和非零特征值乘积上界。"""
    E, O = F
    if not E * O:
        return False
    f = len(units(q))
    K = size(list(zip(R, X)))
    b = K ** (3 * q // 2)
    for p in factor(E * O):
        if p == 3:
            continue
        if p < 0:
            return f <= 2 or 300001 ** (f - 2) <= b
        n = 2 * f if O % p == 0 and p != 2 else f
        if p ** (n - 2) > b:
            return False
        s = num(q, R, X, p)
        if s < n:
            return False
        b //= p ** (s - 2)
        if b <= 0:
            return False
    return True


def has_other_zero(q, R, X):
    # 整系数多项式的每个单位根及其所有共轭同时为根。
    A = [0] * (3 * q)
    for r, x in zip(R, X):
        A[(r * q + x * 3) % (3 * q)] += 1
    T = fmpz_poly(A)
    return any(
        not T % fmpz_poly.cyclotomic(n)
        for n in range(1, 3 * q + 1)
        if 3 * q % n == 0 and n != 6
    )


if __name__ == "__main__":
    CT = collections.defaultdict(collections.Counter)
    for line in sys.stdin:
        q, k, *U = map(int, line.split())
        R, X = U[:7], U[7:]
        C = CT[q]
        C["初筛"] += 1
        assert k == num(q, R, X, 7)
        F = getf(q, tuple(sorted(X)))
        if not passes2(q, R, X, F):
            continue
        if has_other_zero(q, R, X):
            continue
        C["保留"] += 1
        print(line, end="")
    for q, C in CT.items():
        print(q, C["初筛"], C["保留"], file=sys.stderr)
