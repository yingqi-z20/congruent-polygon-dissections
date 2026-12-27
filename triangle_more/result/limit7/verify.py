"""检查角度阶数上界中的算术不等式。用 powers.cpp 的标准输出作为输入。"""

from fractions import Fraction as Fr
import math
import sys


def primes(n):
    return [
        p
        for p in range(2, n + 1)
        if p != 3 and all(p % k for k in range(2, math.isqrt(p) + 1))
    ]


def elementary_bounds():
    P = primes(97)

    def row(t):
        n = max(10**6, math.prod(P[:t]))
        gamma = math.prod(Fr(p - 1, p) for p in P[:t])
        g = gamma - Fr(2, n)
        return n, gamma, g

    for t in range(1, 8):
        n, gamma, g = row(t)
        for s in range(2, 7):
            assert 6 ** (s - 1) < gamma ** (s - 1) * s * n
    # t >= 7 后 q 的下界每步增长 p，而 γ 的下界乘 (p-1)/p。
    assert (P[7] - 1) ** 5 > P[7] ** 4
    params = [
        (2, 15, 14, 50000000),
        (3, 15, 14, 50000000),
        (4, 13, 19, 80000000),
        (5, 9, 21, 7000000),
        (6, 7, 23, 1500000),
    ]

    def upper(K, g, B):
        # K^(3/(2g))/7 < B
        j = math.ceil(Fr(1500) / g)
        assert K**j < (7 * B) ** 1000

    for s, K, t, B in params:
        n, gamma, g = row(t)
        upper(K, g, B)
        assert s * n > (2 * (2 * B + 20)) ** (s - 1)
        # 后续 1/g 的每步增量不超过 1/(g_t(p_{t+1}−1))
        assert 2 ** (s - 1) < P[t]
        assert K ** math.ceil(Fr(1500) / (g * (P[t] - 1))) < 2**1000
        n, gamma, g = row(t - 1)
        for j in range(1, t):
            upper(K, row(j)[2], 2000000 if s == 6 else 10**8)
        assert s * 10**6 > (2 * (11 if s == 6 else 22)) ** (s - 1)
    # 64 ≤ q < 10^6 时至多有六个不同的素因子
    assert math.prod(P[:7]) > 10**6
    upper(15, row(6)[1] - Fr(2, 64), 5000000)
    assert 4**32 > 21 * 10**16 * 33


def small_orders():
    # 返回去掉 3、7 后不同素因子的乘积。达到目标即可提前返回。
    def lower(n, target):
        for p in [3, 7]:
            while n % p == 0:
                n //= p
        v = 1
        i = 2
        while i * i <= n:
            if i * v >= target:
                return target
            if n % i == 0:
                v *= i
                while n % i == 0:
                    n //= i
            i += 1 if i == 2 else 2
        return v * n

    for L in range(7, 33):
        if L % 3 == 0:
            continue
        target = {
            7: 379,
            8: 1685,
            10: 141361,
            11: 624493,
            13: 9814741,
            14: 5380663,
        }.get(L, 10**8)
        for a in [4, 5, 6]:
            B = a**L - (a - 7) ** L
            if B > 21 * 10**16 * L:
                continue
            assert lower(B, target) >= target


def remaining():
    N = 10**6
    phi = list(range(N))
    for i in range(2, N):
        if phi[i] == i:
            for j in range(i, N, i):
                phi[j] -= phi[j] // i
    # 对每个 K,L,R 先以整数幂验证 R≤K^(3q/(2φ(q)−4))/7 所需的比值上界。
    for s, K in [(2, 15), (3, 15), (4, 13), (5, 9), (6, 7)]:
        allowed = set()
        for L, R in [(7, 379), (8, 1685), (10, 141361), (11, 624493)]:
            lo, t = 0, 10000
            while t - lo > 1:
                u = (t + lo) // 2
                if K**30000 >= (7 * R) ** (2 * u):
                    lo = u
                else:
                    t = u
            assert K**30000 < (7 * R) ** (2 * t)
            for q in range(64, N, 2):
                if not q % 3 or q % L or s * q > (2 * L) ** (s - 1):
                    continue
                if phi[q] * L <= 3 * q or (phi[q] - 2) * 10000 >= t * q:
                    continue
                if K ** (3 * q) >= (7 * R) ** (2 * (phi[q] - 2)):
                    allowed.add(q)
        Q = {
            q
            for q in range(64, N, 2)
            if q % 3 and s * q * phi[q] ** (s - 1) <= (6 * q) ** (s - 1)
        }
        print(s, len(Q), len(allowed), len(Q | allowed), max(Q | allowed, default=0))
        assert max(Q | allowed, default=0) <= 850850


if __name__ == "__main__":
    assert __debug__
    exceptional = [tuple(map(int, line.split())) for line in sys.stdin]
    assert exceptional == [
        (5, 4),
        (409, 5),
        (66161, 6),
        (250829, 4),
        (534851, 6),
        (3152573, 6),
    ]
    for p, a in exceptional:
        assert pow(a, p - 1, p**3) != pow(7 - a, p - 1, p**3)
    elementary_bounds()
    small_orders()
    remaining()
