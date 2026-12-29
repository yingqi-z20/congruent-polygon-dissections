"""Exact integer and rational checks for the disk inequalities in local.md."""

from collections import Counter
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run without -O")


def row(i, j, k, q):
    return [
        (i, j, k),
        (j, k, i),
        (k, i, j),
        (i + 1, j - 1, k),
        (i + 1, j - q, k - 1 + q),
        (j + 1, i - 1, k),
        (j + 1, i - q, k - 1 + q),
    ]


def grid(n):
    if n == 1:
        return [(-2, 0, 0, 1), (3, 0, 1, 0)]
    if n == 2:
        return [(3, 0, 0, 2), (-1, 0, 1, 1), (6, 0, 2, 0), (-4, 1, 1, 0)]
    return [
        (3, 0, n - 2, 2),
        (-3, 0, n - 1, 1),
        (13, 0, n, 0),
        (4, 1, 0, n - 1),
        (-2, 1, 1, n - 2),
        (-1, 1, n - 3, 2),
        (1, 1, n - 2, 1),
        (-3, 2, 0, n - 2),
        (3, 2, n - 2, 0),
        (-3, n - 3, 0, 3),
        (1, n - 2, 0, 2),
        (-5, n - 1, 0, 1),
        (-5, n - 1, 1, 0),
    ]


def check_grid(n):
    w = grid(n)
    assert sum(r[0] for r in w) > 0
    assert sum(abs(r[0]) for r in w) <= 16 * sum(r[0] for r in w)
    count = Counter()
    for c, i, j, k in w:
        assert i + j + k == n and min(i, j, k) >= 0
        for x, y, z in row(i, j, k, 0):
            if min(x - 1, y, z) >= 0:
                count[x, y, z] += c
    assert all(v <= 0 for v in count.values())


def near(q, total):
    b, c, d, e = q / 3, 4 * q / 3, 1 - 2 * q / 3, 1 + q / 3
    return [
        (2, b, b, None),
        (1, None, c, b),
        (-1, c, b, None),
        (1, None, d, c),
        (-1, c, None, d),
        (-1, None, e, b),
        (1, e, b, None),
        (-1, d, None, e),
    ], q / 3


def far(q, total):
    a, b, c, d = q - F(5, 16), F(11, 16) - q, F(11, 16), F(11, 16) + q
    return [
        (2, a, a, None),
        (1, c, None, a),
        (2, b, a, None),
        (1, None, c, a),
        (-2, None, c, c),
        (-2, None, d, a),
        (1, d, a, None),
        (-1, None, d, c),
    ], F(1, 16)


# Each coordinate is affine in q and total=1/h. Evaluate it at three
# noncollinear points. A formal cancellation must hold at all three.
def check_table(table, left, right, bound):
    t = F(5, 2)

    def evaluate(q, total):
        rows, gap = table(q, total)
        buf = []
        for weight, *x in rows:
            x[x.index(None)] = total - sum(y for y in x if y is not None)
            assert min(x) >= gap
            buf.append((weight, row(*x, q), gap))
        return buf

    W = [evaluate(*arg) for arg in [(left, t), (right, t), (left, t + 1)]]
    csum = sum(v for v, _, _ in W[0])
    assert csum > 0 and sum(abs(v) for v, _, _ in W[0]) <= bound * csum
    count = Counter()
    for s in zip(*W):
        assert len({v for v, _, _ in s}) == 1
        for triple in zip(*(x for _, x, _ in s)):
            count[triple] += s[0][0]
    for triple, c in count.items():
        if c <= 0:
            continue
        for index, threshold in enumerate((1, 0, 0)):
            if triple[2][index] == triple[0][index] and all(
                triple[j][index] <= threshold - W[j][0][2] for j in (0, 1)
            ):
                break
        else:
            raise AssertionError((triple, c))


if __name__ == "__main__":
    for n in range(1, 10):
        check_grid(n)
    check_table(near, F(0), F(3, 8), 9)
    check_table(far, F(3, 8), F(1, 2), 6)
    print("Verified the grid and two affine tables.")
