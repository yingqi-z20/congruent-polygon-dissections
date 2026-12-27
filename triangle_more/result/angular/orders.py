"""按 q 的欧拉函数及两位置结果界定剩余群阶。"""

import math
from functools import lru_cache

N = 850850
phi = list(range(N + 1))
for p in range(2, N + 1):
    if phi[p] == p:
        for i in range(p, N + 1, p):
            phi[i] -= phi[i] // p


@lru_cache(None)
def admissible(s):
    K = [0, 0, 15, 15, 13, 9][s]
    Q = []
    exceptions = []
    for q in range(64, N + 1, 2):
        if q % 3 == 0:
            continue
        n = q if s == 5 else q // 2
        if s * n * phi[q] ** (s - 1) <= (6 * q) ** (s - 1):
            Q.append(q)
        if s == 5:
            # 上界篇已验 s=5 时无额外例外
            continue
        for L, R in [(7, 379), (8, 1685), (10, 141361), (11, 624493)]:
            if n % L or s * n > (2 * L) ** (s - 1) or phi[q] * L <= 3 * q:
                continue
            if K ** (3 * q) >= (7 * R) ** (2 * phi[q] - 4):
                exceptions.append(q)
                break
    return tuple(Q), tuple(exceptions)


@lru_cache(None)
def candidates(s):
    a, b = admissible(s)
    return sorted(set(a + b))


@lru_cache(None)
def delimit(K, q):
    # 取整数上界，舍入只影响松紧，后续作幂检验
    t = K ** (1.5 * q / (phi[q] - 2)) / 7
    a = int(t) + 1
    assert (7 * a) ** (2 * phi[q] - 4) > K ** (3 * q)
    return a


@lru_cache(None)
def divs(n):
    return [i for i in range(1, n + 1) if n % i == 0]


@lru_cache(None)
def units(n):
    return [i for i in range(1, n) if math.gcd(i, n) == 1]


if __name__ == "__main__":
    for s in (2, 3, 4, 5):
        a, b = admissible(s)
        c = candidates(s)
        print(s, len(a), len(b), len(c), max(c, default=0))
        if s <= 3:
            print(c)
