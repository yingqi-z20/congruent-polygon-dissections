"""Canonical enumeration for 十四阶.md. Labels 7..13 mean -r^(label-7)."""
from itertools import combinations_with_replacement

if not __debug__:
    raise RuntimeError('Enable assertions')


def parity_difference(group, parity):
    d = [0] * 7
    for a in group:
        for b in group:
            d[(a-b) % 7] += (-1)**(parity * (a//7 + b//7))
    return tuple(d)


def transform(group, scale, offset, toggle):
    return tuple(sorted((a*scale+offset) % 7 + 7*((a//7+toggle) % 2) for a in group))


def normalized(group, scale=1):
    return min(transform(group, scale, shift, flip)
               for shift in range(7) for flip in (0, 1))


def representatives(size):
    return sorted({normalized(x) for x in combinations_with_replacement(range(14), size)
                   if max(x.count(a) for a in x) <= 2})


def opposite_count(group):
    return sum(min(group.count(i), group.count(i+7)) for i in range(7))


def catalog(n):
    seen = set()
    for x in representatives(n):
        for y in representatives(6-n):
            # Both groups normalized, so both contain 0.
            assert x[0] == y[0] == 0
            if all(a < 7 for a in x+y) or all(a % 7 == 0 for a in x+y):
                continue
            if not any(parity_difference(x, p) == parity_difference(y, p) for p in (0, 1)):
                continue
            forms = [(normalized(x, j), normalized(y, j*s))
                     for j in range(1, 7) for s in (1, -1)]
            if n == 3:
                forms += [(b, a) for a, b in forms]
            pair = min(forms)
            if pair not in seen:
                seen.add(pair)
                yield pair


if __name__ == '__main__':
    for n in (5, 4, 3):
        print(n, 'direct placements')
        for x, y in catalog(n):
            print(' ', x, y)
