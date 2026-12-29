"""Check integer combinations of two local row equations near (3,7)."""
from collections import Counter


W0 = {
    (-8, -1): 4, (-8, 0): 4, (-8, 1): 4,
    (-7, -2): -4, (-7, 0): 4, (-7, 1): 8,
    (-6, -2): -4, (-6, -1): -4, (-6, 1): 8, (-6, 2): 8,
    (-5, -1): -4, (-5, 0): -4, (-5, 2): 8,
    (-4, -2): 4, (-4, 0): -4, (-4, 2): 8, (-4, 3): 8,
    (-3, -3): -4, (-3, -1): 4, (-3, 2): 8, (-3, 3): 16,
    (-2, -3): -4, (-2, -2): -4, (-2, 3): 16, (-2, 4): 16,
    (-1, -2): -4, (-1, -1): -4, (-1, 2): -16, (-1, 4): 16,
    (0, -3): 4, (0, -1): -4, (0, 0): -4, (0, 1): 16, (0, 3): -16,
    (1, -4): -4, (1, -2): 4, (1, 1): 16, (1, 2): 16,
    (2, -4): -4, (2, -3): -4, (2, 2): 1, (2, 3): 1,
    (3, -3): -4, (3, -2): -2, (3, 1): -1, (3, 3): 1,
    (4, -3): -2, (4, -2): -2, (4, 0): 1, (4, 2): -1,
    (5, -2): -2, (5, 0): 1, (5, 1): 1,
    (6, -2): -2, (6, -1): -2, (6, 1): 1, (6, 2): 1,
    (7, -1): -2, (7, 0): -1, (7, 2): 1,
    (8, -1): -1, (8, 0): -1, (8, 1): -1,
}

W1 = {
    (-5, 0): -1,
    (-4, -2): 1, (-4, -1): 1,
    (-3, -3): -1, (-3, -1): 1, (-3, 0): 1,
    (-2, -3): -1, (-2, -2): -1, (-2, 0): 1, (-2, 1): 1,
    (-1, -2): -1, (-1, -1): -1, (-1, 1): 1,
    (0, -3): 1, (0, -1): -1, (0, 0): -1, (0, 1): 1, (0, 2): 1,
    (1, -4): -1, (1, -2): 1, (1, 0): -1, (1, 2): 1,
    (2, -4): -1, (2, -3): -1, (2, -1): 1, (2, 1): -1,
    (3, -3): -1, (3, -1): 1, (3, 0): 1,
    (4, -3): -1, (4, -2): -1, (4, 0): 1, (4, 1): 1,
    (5, -2): -1, (5, -1): -1, (5, 1): 1,
    (6, -1): -1, (6, 0): -1,
    (7, -2): 1,
}


def check(j, t, first):
    if not __debug__:
        raise RuntimeError('assertions required')
    target = {(0, 0): -20, (1, 2): 15} if not j else {(0, 0): -1}
    total = Counter()
    for (i, k), a in first.items():
        b = target.get((i, k), 0) - a
        # a times (P_{s-a}+P_{s+b}+M_s), b times (M_{s+a}+M_{s-b}+P_s).
        for e, u in ((1, a), (-1, b)):
            total[i-e, k, e] += u
            total[i, k-e, e] += u
            total[i, k, -e] += u
    assert set(target) <= set(first)

    def empty(i, k):
        assert max(abs(i), abs(k), abs(i+k)) <= 11
        q = (3*i-7*k) % 19
        if j and q == 1:
            return True
        if q or (i, k) == (0, 0):
            return False
        # Equal to the origin would require i-k=0 mod 6 and
        # i*(a-3)=k*(b-7), both errors being strictly positive.
        assert (i-k) % 6 or i*k <= 0
        return True

    valid = Counter()
    for (i, k, e), amount in total.items():
        w = (e*(6*i-14*k-j)-t+19) % 38-19
        assert max(abs(i), abs(k), abs(i+k)) <= 10
        if abs(w) < 8 or empty(i, k) or empty(i+e, k) or empty(i, k+e):
            continue
        assert amount >= 0, (i, k, e, amount)
        valid[amount] += 1
    upper = target[0, 0] + sum(max(x, 0) for x in target.values())
    assert upper < 0
    print('J', j, 'T', t, 'rows', len(first), 'column counts', sorted(valid.items()), 'upper', upper)


if __name__ == '__main__':
    check(0, 0, W0)
    check(1, 1, W1)
    check(1, -1, W1)
