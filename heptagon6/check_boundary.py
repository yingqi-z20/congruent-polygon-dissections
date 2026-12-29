"""Check 母边薄带.md by choosing the centers first, then assigning signs.

A forward incidence is + (1 + j + 7 * mirror). A backward incidence has
the opposite sign. Internally used interval and endpoint indices are 0..13.
"""
from itertools import product

if not __debug__:
    raise RuntimeError('Enable assertions')

# Third and fourth columns of the angular table. a,b,c,d denote 10..13.
TABLE = {
    (1, 0): ('012345689abcd', ''),
    (1, 1): ('0346789abcd', ''),
    (1, 2): ('456bc', '28'),
    (1, 3): ('345ab', ''),
    (2, 0): ('34ab', ''),
    (2, 1): ('239a', ''),
    (2, 2): ('12389', '5bd'),
    (2, 3): ('123456789abcd', ''),
    (3, 0): ('3b', ''),
    (3, 1): ('23ab', ''),
    (3, 2): ('012389ab', ''),
    (3, 3): ('236789abcd', '0'),
}


def arrangements(s, b):
    for choices in product((0, 1), repeat=7):
        centers = {j for j, x in enumerate(choices) if x}
        covered = {(j+k) % 7 for j in centers for k in (-s, s)}
        if len(covered) != 2*len(centers):
            continue
        groups = [(j+1, j+8) for j in centers]
        groups += [(-1-(i-b) % 7, -8-(i+b) % 7) for i in set(range(7))-covered]
        yield from product(*groups)


def angle(t, i):
    u = abs(i)-1
    return ((t if u < 7 else -t) + 8*(7-u) + (28 if i < 0 else 0)) % 56


def check():
    for (s, b), (strings, isolated) in TABLE.items():
        rows = list(arrangements(s, b))
        for t in range(0, 56, 2):
            valid = any(all(abs(angle(t, i)-28) <= 10 for i in a) for a in rows)
            expected = (any((t-4*int(j, 16)+2) % 56 <= 4 for j in strings)
                        or any(t == 4*int(j, 16)+2 for j in isolated))
            assert valid == expected
    cases = {(1, 1, 34): (3, -12), (2, 2, 54): (13, -2), (3, 1, 46): (14, -1),
             (3, 2, 46): (14, -1), (3, 3, 46): (14, -1)}
    for (s, b, t), (a, z) in cases.items():
        transitions = set()
        labels = {a: 1, z: 2}
        for opt in arrangements(s, b):
            if all(18 <= angle(t, i) <= 46 for i in opt):
                left = sum(labels[-i] for i in opt if angle(t, i) == 46)
                right = sum(labels[i] for i in opt if angle(t, i) == 18)
                transitions.add((left, right))
        if (s, b) == (3, 1):
            assert transitions == {(0, 1), (2, 0), (0, 3), (3, 0)}
        elif (s, b) == (3, 2):
            assert transitions == {(0, 1), (1, 1), (2, 2), (2, 0)}
        else:
            assert transitions == {(0, 1), (1, 0), (0, 2), (2, 0)}
    print('12 angular rows and 5 transition tables verified')


if __name__ == '__main__':
    check()
