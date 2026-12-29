"""The two remaining angle classes of order 36.
Only small modular ranks are used; no assumption that unknowns are rational.
"""

from itertools import combinations_with_replacement
import six
from eight import split

P = 37
U = 2
assert len({pow(U, i, P) for i in range(36)}) == 36


def cases(T):
    B = split(T, 2)
    A, C = B[1], B[2]
    assert all(i == j for i, j in C)
    assert len(A) == 8 and len(C) == 10
    assert len({i for i, j in A}) == len({j for i, j in A}) == 8
    assert all((36 - i, 36 - j) in A for i, j in A)
    for r, c in A:
        if r < 18:
            yield (
                (r, c),
                [f for (i, j), f in A.items() if i not in (r, 36 - r)]
                + [f for (i, j), f in C.items() if i not in (r, c, 36 - r, 36 - c)],
            )
    for r in T.ker:
        if r < 18:
            yield (
                (r, r),
                list(A.values())
                + [f for (i, j), f in C.items() if i not in (r, 36 - r)],
            )


def check(T):
    print("modes", T.ker)
    cols = list(combinations_with_replacement(range(6), 4))
    for pair, forms in cases(T):
        rows = []
        for f in forms:
            # Full homogeneous Macaulay matrix in degree 4.
            if not f:
                continue
            d = f.total_degree()
            assert d in (1, 2)
            for u in combinations_with_replacement(range(6), 4 - d):
                row = [0] * len(cols)
                for k, v in f.to_dict().items():
                    assert sum(k) == d
                    row[cols.index(tuple(sorted(u + six.repseq(k))))] = int(v)
                rows.append(row)
        rank = six.mat(rows, P).rank()
        assert rank == len(cols) == 126
        print(pair, len(rows), rank)


if __name__ == "__main__":
    six.p = P
    for pos, neg, expected in [
        ((0, 1, 4, 7), (0,), [3, 4, 8, 15, 16, 20, 21, 28, 32, 33]),
        ((0, 1, 6), (0, 16), [2, 3, 10, 14, 15, 21, 22, 26, 33, 34]),
    ]:
        T = six.System(pos, neg, 36, U)
        assert T.ker == expected
        assert all(len(T.l[i]) == 1 for i in expected)
        check(T)
