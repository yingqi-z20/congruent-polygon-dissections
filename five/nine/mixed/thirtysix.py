"""Second and fourth order equations for the exceptional m=36 bands."""

import six
from itertools import combinations
from eight import split
from math import gcd

P = (366111 << 540) + 1
Q = 58 * P + 1
Z = pow(11, (P - 1) // 36, P)
assert P > 130**72
assert pow(Z, 18, P) == P - 1 and pow(Z, 12, P) != 1 and (1 << 1080) > P
assert (Z**12 - Z**6 + 1) % P == 0
assert pow(2, Q - 1, Q) == 1 and gcd(pow(2, 58, Q) - 1, Q) == 1 and P * P > Q


def eqs(T, t):
    A, M, third, C = split(T)[1:]
    assert not A and not third
    pairs = {j: ((j - 1) % 36, (j + 1) % 36) for j in range(3 if t == 1 else 0, 36, 6)}
    assert T.ker == sorted([i for k in pairs.values() for i in k])
    assert all(len(T.l[i]) == 1 for i in T.ker)
    assert all(abs(i - j) in (0, 2, 34) for i, j in M)

    def block(j, H=M, k=None):
        return [H[x, y] for x in pairs[j] for y in pairs[j if k is None else k]]

    def det(j):
        a, b, c, d = block(j)
        return a * d - b * c

    def adj(j):
        a, b, c, d = block(j)
        return d, -b, -c, a

    def mul(L, R):
        a, b, c, d = L
        e, f, g, h = R
        return a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h

    zeros = [
        x
        for n in range(2, 7)
        for x in combinations(pairs, n)
        if all((-j) % 36 in x for j in x)
    ]
    for V in zeros:
        if len(V) > 2 and any(len(W) > 2 and set(W) < set(V) for W in zeros):
            continue
        F = [x for i in V for x in block(i)]
        if len(V) == 2:
            for i in pairs:
                if i not in V:
                    F.append(det(i))
                for j in pairs:
                    H = block(i, C, j)
                    if i not in V:
                        H = mul(adj(i), H)
                    if j not in V and j != i:
                        H = mul(H, adj(j))
                    if i == j and i not in V:
                        F.append(H[0] + H[3])
                    else:
                        F.extend(f for f in H if f)
        yield V, F


def run(t):
    T = six.System(
        *(((30, 6, 0, 1), (35,)) if t == 1 else ((30, 6, 1), (35, 0))), 36, Z
    )
    U = six.planes(T, t - 1)
    assert all(six.mat(A, P).rank() == 2 for A in U)
    print(t, T.ker, flush=True)
    ex = (
        [[1, -T.pows[35], 0, 0, -1, T.pows[35]], [1, -1, 1, -1, 0, 0]] if t == 3 else []
    )
    found = set()
    for V, F in eqs(T, t):
        print(V, len(F), flush=True)
        X = six.space(T, F, U, 10)
        if X is None:
            print("zero residual")
            continue
        pts = list(six.eig(X))
        off = [v for v in pts if six.off(v, U)]
        K = [six.test(T, v) for v in off]
        print(
            "joint", len(pts), "outside", len(off), "nullities", sorted(K), flush=True
        )
        for pt, d in zip(off, K):
            if d < 8:
                continue
            hits = [i for i, v in enumerate(ex) if six.mat([pt, v], P).rank() == 1]
            assert len(hits) == 1
            found.update(hits)
    assert found == set(range(len(ex)))
    print("remaining lines", sorted(found))


if __name__ == "__main__":
    six.p = P
    six.q = Q
    for t in (1, 3):
        run(t)
    print("checked 36")
