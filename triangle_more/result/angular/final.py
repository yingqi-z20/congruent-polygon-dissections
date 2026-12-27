"""将根计数中未排除的倍数类恢复为角度，直接计算实际模七核维数。"""

from large import *
from flint import nmod_poly


def restore(s, q, z, M, R, y, w):
    p = max(i for i in divs(q) if phi[i] == i - 1)
    C = q // p
    U = [0]
    for j in range(1, s):
        U.append(y % p)
        y //= p
    assert y == 0
    k = pow(C, -1, p)
    X = [a + C * ((U[i] - a) * k % p) for a, i in zip(z, M)]
    assert X[0] == X[1] == 0
    assert math.gcd(q, *X) == 1
    assert len({t % (q // 2) for t in X}) == s
    return X


def verify(s, q, z, M, R, y, w):
    X = restore(s, q, z, M, R, y, w)
    A = [0] * (3 * q)
    for t, r in zip(X, R):
        A[(q * r + 3 * t) % (3 * q)] += 1
    Y = nmod_poly([0, 1], 7)
    F = nmod_poly(A, 7)
    k = F.gcd(Y ** (3 * q) - 1).degree()
    assert k < phi[q]
    return k


if __name__ == "__main__":
    rows = json.load(open(sys.argv[1]))
    C = collections.defaultdict(list)
    for row in rows:
        C[row[0], row[1]].append(verify(*row))
    for (s, q), Z in C.items():
        print(s, q, len(Z), max(Z), phi[q])
