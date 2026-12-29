"""Recheck the 31 classes and the phase counts without 4 by 4 Fourier blocks.

Encode the rotation group by a single residue mod 14. Compute ranks of the
original sparse 28 by 28 matrices. Use no project input files.
"""
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import gcd

if not __debug__:
    raise RuntimeError('Enable assertions')


def anchor(x):
    return min(tuple(sorted((i-a) % 14 for i in x)) for a in x)


@lru_cache(None)
def orbit(x, slope):
    return anchor(tuple(i*slope % 14 for i in x))


@lru_cache(None)
def groups(n):
    return sorted({anchor((0,)+y) for y in combinations_with_replacement(range(14), n-1)
                   if max(((0,)+y).count(i) for i in (0,)+y) <= 2})


def verify_catalog(n):
    # Test the two polynomial conditions as identities modulo Y^7-1.
    def distances(x, p):
        return tuple(sum((-1)**(p*(a-b)) for a in x for b in x if (a-b-i) % 7 == 0)
                     for i in range(7))

    found = set()
    for x in groups(n):
        for y in groups(6-n):
            if gcd(14, *x, *y) != 1:
                continue
            if all(distances(x, p) != distances(y, p) for p in (0, 1)):
                continue
            forms = [(orbit(x, a), orbit(y, a*s))
                     for a in (1, 3, 5, 9, 11, 13) for s in (1, -1)]
            if n == 3:
                forms += [(v, u) for u, v in forms]
            found.add(min(forms))
    return found


def matrix_pattern(x, y):
    rotations = [i % 7 + 7*(i % 2) for i in x+y]
    # The label j above describes (-1)^j r^j.
    is_ref = [int(j >= len(x)) for j in range(6)]
    zero = next((i, j) for i in range(6) for j in range(i+1, 6)
                if is_ref[i] == is_ref[j] and (rotations[i]//7 != rotations[j]//7))
    return zero, [[(h + (-1)**c * u) % 14 + 14*(c ^ f)
                   for u, f in zip(x+y, is_ref)] for c in (0, 1) for h in range(14)]


def passes(pattern, digits, sign, multiple):
    powers = tuple(pow(7, multiple*i, 29) for i in digits)
    minus = tuple(pow(t, -1, 29) for t in powers)
    rows = {}
    for i, indices in enumerate(pattern):
        entries = powers if (-1)**i * (1 if i < 14 else sign) == 1 else minus
        u = {}
        for j, v in zip(indices, entries):
            u[j] = u.get(j, 0)+v
        u = {j: v % 29 for j, v in u.items() if v % 29 != 0}
        while u:
            k = min(u)
            if k not in rows:
                inv = pow(u[k], -1, 29)
                rows[k] = [(j, v*inv % 29) for j, v in u.items()]
                if len(rows) > 24:
                    return False
                break
            a = u[k]
            for j, v in rows[k]:
                z = (u.get(j, 0) - a*v) % 29
                if z == 0:
                    u.pop(j, None)
                else:
                    u[j] = z
    return True


def run():
    for n in (5, 4, 3):
        shapes = verify_catalog(n)
        print('catalog size', n, len(shapes), flush=True)
        assert len(shapes) == {5: 5, 4: 11, 3: 15}[n]
        max_left = 0
        for x, y in sorted(shapes):
            zero, pattern = matrix_pattern(x, y)
            counts = []
            for sign in (1, -1):
                keep = 0
                for k in range(4):
                    for tail in product(range(7), repeat=3-k):
                        v = iter((0,)*k + (1,) + tail)
                        digits = tuple(0 if i in zero else next(v) for i in range(6))
                        if all(passes(pattern, digits, sign, m) for m in (1, 2, 3)):
                            keep += 1
                counts.append(keep)
            if not any(counts):
                assert n == 4 and y == (0, 0)
                # Convert the exceptional pair of the main proof to mod 14.
                w = (0, 8, 10, 13)
                assert x == min(orbit(w, a) for a in (1, 3, 5, 9, 11, 13))
                print('excluded pair in mod-14 notation', x, y)
            else:
                p, q = (sum(min(a.count(i), a.count(i+7)) for i in range(7))
                        for a in (x, y))
                if n > 3:
                    assert p >= n-3
                elif not (p and q):
                    assert sorted(t % 7 for t in x) in [
                        sorted((a*t + b) % 7 for t in y)
                        for a in (1, -1) for b in range(7)]
            max_left = max(max_left, *counts)
        assert max_left == {5: 48, 4: 52, 3: 39}[n]
        print('maximum', max_left, flush=True)


if __name__ == '__main__':
    run()
