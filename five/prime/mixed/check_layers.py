"""Exact replay for the last table of 两层递推.md, plus nonessential
cross-checks of its sign and reflection patterns at rational angles.
Angles below are multiples of pi. No floating-point trigonometry.
"""

from collections import Counter
from fractions import Fraction as Q


def sine_key(x):
    # sin(pi*x) has the same order as this value.
    return Q(1, 2) - abs((x + Q(1, 2)) % 2 - 1)


def table():
    # Depth x = i sin(pi/5) + j sin(2pi/5).
    sine = [0, 1, 2, 2, 1, 0, -1, -2, -2, -1]
    weights = [
        [-2, 1, 9, -2, -3, 5, -3, 2, -9, -3],
        [2, 0, -6, 0, 0, -3, 1, 0, 6, 2],
    ]

    def vector(k):
        return ((k == 1) - (k == -1), (k == 2) - (k == -2))

    # Substitution of 3/2 for the ratio sin(2pi/5)/sin(pi/5) is used
    # only after checking the sign on the whole open interval (1,2).
    def nonnegative(i, j):
        assert (i + j) * (i + 2 * j) >= 0
        return 2 * i + 3 * j >= 0

    terms = Counter()
    for depth, row in enumerate(weights):
        for a, w in enumerate(row):
            for b, shift in [
                (a - 1, 0),
                (a + 5, 0),
                (-a, 0),
                (a - 2, sine[a]),
                (-a - 2, -sine[a]),
            ]:
                b %= 10
                i, j = vector(shift)
                i += depth
                u, v = vector(sine[(b + 2) % 10])
                if nonnegative(i, j) and nonnegative(i - u, j - v):
                    terms[b, i, j] += w
    result = {k: w for k, w in sorted(terms.items()) if w}
    assert result == {(2, 2, 0): 1, (9, 2, 0): 2}
    assert sum(map(sum, weights)) == -3
    print("A=pi/5, coefficients (angle, depth1, depth2)", result, "sum -3")


def check(t, s, m):
    n = 3 * m + 1
    a = (1 - 1 / t) / 3
    assert a > 0 if s == -1 else a > Q(1, 5)
    u = (s - a) / 2
    theta = (n * a - m) / 2
    assert s * theta <= 0
    q = sine_key(abs(theta))
    assert (2 * theta - n * a) % 1 == 0 and (2 * (theta - u) - (n + 1) * a) % 1 == 0
    eps = [1, 1, 1]
    for j in range(m):
        r = (-1) ** j
        eps.extend([r, -r, -r])
    if not m:
        eps.append(1)
    for j, c in enumerate(eps, -2):
        assert s * c * sine_key(theta - j * a + u) > 0
        assert s * c * sine_key(-theta + (j + 1) * a + u) > 0
    sig = {-2: 1, -1: 1}
    for j in range(1, n):
        sig[j] = (-1) ** ((j + 2) // 3)
    if not m:
        sig[2] = -1
    for j, c in sig.items():
        assert c * sine_key(theta - j * a) > q
        assert c * sine_key(-theta + 2 * u + (j + 1) * a) > q
    if not m:
        return

    def replay(j, start, sign):
        # Work with two independent starting coordinates.
        a, b = (1, 0), (0, 1)
        seq = [a, b]
        for i in range(start, j - 1):
            u, v = seq[-2:]
            d = (sign(i + 1) - sign(i - 2)) // 2
            seq.append(tuple(sign(i - 1) * (sign(i) * x - d * y) for x, y in zip(u, v)))
        assert all(v == [a, b, (1, 1)][i % 3] for i, v in enumerate(seq))
        return seq[-1]

    assert replay(n, 1, lambda j: eps[j + 2]) == (1, 0)
    assert replay(n, 3, sig.__getitem__) == (0, 1)


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Assertions required")
    table()
    cases = 0
    for m in range(51):
        for s in (1, -1):
            for d in (Q(0), Q(1, 100), Q(3, 2), Q(299, 100)):
                t = 3 * m + 1 - s * d
                if t <= 1 or (s == 1 and t <= Q(5, 2)):
                    continue
                check(t, s, m)
                cases += 1
    print("optional exact sign and recursion tests", cases, "m <= 50")
