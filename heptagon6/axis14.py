"""Verify the first-order and angular calculations in 十四阶镜轴.md."""
from itertools import combinations

from angles14 import catalog, parity_difference

if not __debug__:
    raise RuntimeError("Enable assertions")


def rank(rows, p):
    m = [[v % p for v in row] for row in rows]
    n = 0
    for j in range(len(m[0])):
        i = next((i for i in range(n, len(m)) if m[i][j]), None)
        if i is None:
            continue
        m[n], m[i] = m[i], m[n]
        for k in range(n+1, len(m)):
            factor = m[k][j] * pow(m[n][j], -1, p) % p
            m[k] = [(x - factor*y) % p for x, y in zip(m[k], m[n])]
        n += 1
    return n


def tests(h):
    p, root = 29, 7
    assert pow(root, 7, p) == 1 and root != 1
    rows = []
    for sign in (1, -1):
        for k in range(7):
            a = [sign**(j//7) * pow(root, k*j, p) % p for j in h]
            b = [pow(x, -1, p) for x in a]
            v = [x*sum(b) % p for x in a] + [x*sum(a) % p for x in b]
            assert (sum(v[:3]) - sum(v[3:])) % p == 0
            rows.append(v)
    total = 0
    for skip in range(7):
        indices = [i for i in range(14) if i % 7 != skip]
        for subset in combinations(indices, 8):
            assert rank([rows[i] for i in subset], p) == 5
            total += 1
    print(h, total, 'rank-five checks')


def run():
    both = [(x, y) for n in (5, 4, 3) for x, y in catalog(n)
            if all(parity_difference(x, p) == parity_difference(y, p) for p in (0, 1))]
    expected = [(0, 0, 8), (0, 1, 7), (0, 1, 9), (0, 1, 10), (0, 1, 11)]
    assert sorted(both) == [(h, h) for h in expected]
    print('angular candidates', both)
    for h in expected[1:4]:
        tests(h)


if __name__ == '__main__':
    run()
