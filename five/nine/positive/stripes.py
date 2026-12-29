"""Exact recipes for partial packings using five residue classes, with a
certified lower bound on area. No meshing. Not an exact dissection of P.
"""

from fractions import Fraction as F
import sys


def basis(j):
    k = j % 9
    return tuple(int(h == k) - int(k >= 6 and h % 3 == k % 3) for h in range(6))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def times(k, a):
    return tuple(k * x for x in a)


def mul(a, b):
    s = (0,) * 6
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            s = add(s, times(u * v, basis(i + j)))
    return s


def trace(x):
    return 6 * x[0] - 3 * x[3]


def power(v, n):
    z = basis(0)
    while n:
        if n & 1:
            z = mul(z, v)
        n //= 2
        v = mul(v, v)
    return z


def make_beta(n, weights):
    # U=1-r^4-r^5; choose coordinates on O mod 5 by an exact congruence.
    unit = add(basis(0), times(-1, add(basis(4), basis(5))))
    b = power(unit, n)
    M = [
        [trace(mul(b, basis(j + i))) % 5 for i in range(6)] + [weights[j]]
        for j in range(6)
    ]
    for h in range(6):
        k = next(k for k in range(h, 6) if M[k][h])
        M[h], M[k] = M[k], M[h]
        M[h] = [(x * pow(M[h][h], -1, 5)) % 5 for x in M[h]]
        for i in range(6):
            if i != h:
                M[i] = [(x - M[i][h] * y) % 5 for x, y in zip(M[i], M[h])]
    co = tuple((row[-1] + 2) % 5 - 2 for row in M)
    beta = mul(b, co)
    assert tuple(trace(mul(beta, basis(j))) % 5 for j in range(6)) == weights
    assert sum(map(abs, co)) <= 12 and any(beta)
    return beta


def rules(angle):
    # At each target colour and slot k, 0 takes the direct incoming edge,
    # 1 takes the reflected one. Tables are indexed by layer, then colour.
    if angle == 110:
        weights = (0, 0, 0, 1, 3, 1)
        groups = ((0, 2), (0, 4), (2, 3))
        decision = [("111", "000"), ("011", "001"), ("100", "110")]
    elif angle == 240:
        weights = (0, 0, 0, 1, 1, 1)
        groups = ((0, 2),) * 3
        decision = [("101", "100")] * 3
    else:
        raise ValueError
    shifts = weights + tuple((-weights[i] - weights[i + 3]) % 5 for i in range(3))
    mapping = {}
    for i, opts in enumerate(decision):
        for target, opt in zip(groups[i], opts):
            for k, ch in enumerate(opt):
                j = i + 3 * k
                b = int(ch)
                # bar(t)/t is -r^-1 for 110 degrees, r^6 for 240 degrees.
                inc = (
                    shifts[j]
                    if not b
                    else (-shifts[j - 1] if angle == 110 else shifts[(j + 6) % 9])
                )
                layer = (i + 1 - 2 * b) % 3
                c = (target - inc) % 5
                key = (layer, c, b)
                assert c not in groups[layer] and key not in mapping
                mapping[key] = j
    assert len(mapping) == 18
    return weights, groups, mapping


def partial(angle, N, n, output=True):
    assert N > 0 and N % (60 if angle == 110 else 15) == 0 and n > 0
    weights, groups, mapping = rules(angle)
    beta = make_beta(n, weights)
    eps = 48 * F(2, 3) ** n
    assert eps < F(1, 10) and N > 8
    # |t| <= 1/N, |beta| >= 16/eps^2.  For phase zero.
    area = (1 - 2 * eps) * (1 - F(8, N)) ** 2 - F(20, N) * eps**2 / 16
    if output:
        print(angle, N, n, "beta", *beta)
        print("target colours", groups)
        print("source (layer,colour,reflected) -> j", sorted(mapping.items()))
        print("area >= %d / 10^9" % (area * 10**9 // 1))
    return area


if __name__ == "__main__":
    N, n = map(int, sys.argv[1:]) if len(sys.argv) > 1 else (926821140, 60)
    for angle in (110, 240):
        partial(angle, N, n)
