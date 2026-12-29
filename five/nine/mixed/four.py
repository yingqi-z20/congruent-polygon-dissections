"""All normalized mixed angle types with N=4 and height lower bound."""
from itertools import product
from math import gcd


def zero(m, exponents):
    if m in [1, 2]:
        return sum(t*((-1)**(k % m)) for k, t in exponents) == 0
    # Phi_{3^a} and Phi_{2*3^a}
    stride = m//(3 if m % 2 else 6)
    sign = 1 if m % 2 else -1
    poly = [0]*m
    for i, t in exponents:
        poly[i % m] += t
    for j in range(m-1, 2*stride-1, -1):
        poly[j-stride] -= sign*poly[j]
        poly[j-2*stride] -= poly[j]
    return not any(poly[:2*stride])


def null(m, A, B):
    F = [(x-y, t) for t, seq in [(1, A), (-1, B)] for x in seq for y in seq]
    total = 0
    for j in range(m):
        if zero(m, [(j*x, t) for x, t in F]):
            total += 1 + zero(m, [(j*x, 1) for x in A])
    return total


def canonical(m, A, B):
    return min((tuple(sorted((x-y)*k % m for x in A)),
                tuple(sorted((x-z)*k % m for x in B)))
               for k in range(m) if gcd(k, m) == 1 for y in A for z in B)


if __name__ == "__main__":
    for m in (1, 2, 3, 6, 9, 18):
        targets = []
        if m == 6:
            targets = [((0, 1, 2, 4), (0,)), ((0, 2, 4), (0, 3))]
        if m == 18:
            targets = [((0, 2, 16, i), (0,)) for i in range(9, 18, 2)]
            targets += [((0, 2, 16), (0, i)) for i in [3, 9]]
        got = set()
        for a, b, c in product(range(m), repeat=3):
            if a > b or gcd(m, a, b, c) != 1:
                continue
            for A, B in [((0, a, b), (0, c)), ((0, a, b, c), (0,))]:
                if len(A) == 4 and b > c:
                    continue
                if null(m, A, B) == 4:
                    got.add(canonical(m, A, B))
        assert len(got) == len(targets)
        assert got == {canonical(m, A, B) for A, B in targets}
        print(m, len(got), sorted(got))
