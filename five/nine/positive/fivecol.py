"""All solutions on a quotient of the translation module of order five.
Normalize the two level-0 target colours to {0,1}. Neither the points of
the entire plane nor the boundary are directly labelled by this quotient.
"""

from itertools import product, combinations
from functools import lru_cache

from collections import defaultdict

from stripes import add, times, mul, basis


@lru_cache(None)
def row(alpha, beta, Z):
    # For the six target slots choose three direct and three reflected.
    result = defaultdict(list)
    for A in combinations(range(6), 3):
        X, Y = set(), set()
        for i in range(6):
            sh = alpha if i in A else beta
            (X if i in A else Y).add((Z[i // 3] - sh[i % 3]) % 5)
        if len(X) == len(Y) == 3:
            x, y = (tuple(q for q in range(5) if q not in z) for z in [X, Y])
            result[x, y].append(A)
    return result


def tables(angle):
    for w in product(range(5), repeat=6):
        if not any(w):
            continue
        v = w + tuple((-x - y) % 5 for x, y in zip(w[:3], w[3:]))
        b = tuple((-v[j - 1]) % 5 for j in range(9)) if angle == 110 else v[6:] + v[:6]

        def ask(i, Y):
            return row(v[i::3], b[i::3], Y)

        I = ask(0, (0, 1))
        for (Z1, Z2), A in I.items():
            B = ask(1, Z1).get((Z2, (0, 1)))
            C = ask(2, Z2).get(((0, 1), Z1))
            if not B or not C:
                continue
            for actions in product(A, B, C):
                mask = [0] * 5
                for i, Z in enumerate([(0, 1), Z1, Z2]):
                    for h, c in enumerate(Z):
                        mask[c] |= 1 << (18 + i)
                        for k in range(3):
                            e = i + 3 * k + 9 * int((h * 3 + k) not in actions[i])
                            mask[c] |= 1 << e
                yield w, tuple(mask)


def example(table):
    w = (0, 0, 2, 4, 4, 0)
    A = (295432, 1329992, 1050912, 599040, 524434)
    B = (1179684, 1462341, 299009, 524434, 599040)
    assert (w, A) in table and (w, B[1:] + B[:1]) in table
    assert any((a ^ b) >> 18 for a, b in zip(A, B))
    links = defaultdict(list)

    def clause(points):
        ab = [(i, v) for i, v in points if (A[i // 21] ^ B[i // 21]) >> (i % 21) & 1]
        if ab:
            (i, a), (j, b) = ab
            links[i].append((j, add(b, times(-1, a))))
            links[j].append((i, add(a, times(-1, b))))

    V = (
        [basis(i) for i in range(9)]
        + [times(-1, basis(i - 1)) for i in range(9)]
        + [(0,) * 6] * 3
    )
    weights = [sum(x * y for x, y in zip(w, v)) for v in V]
    for h in range(5):
        for i in range(3):
            for j in range(i, 9, 3):
                clause([(21 * h + k, (0,) * 6) for k in (18 + i, j, j + 9)])
            for j in ((i - 1) % 3, 9 + (i + 1) % 3):
                clause(
                    [
                        (((h + weights[k]) % 5) * 21 + k, V[k])
                        for k in (18 + i, j, j + 3, j + 6)
                    ]
                )
    stack = [next(iter(links))]
    pos = {stack[0]: (0,) * 6}
    displacements = set()
    while stack:
        i = stack.pop()
        for j, v in links[i]:
            p = add(pos[i], v)
            if j not in pos:
                pos[j] = p
                stack.append(j)
            else:
                e = add(p, times(-1, pos[j]))
                if any(e):
                    displacements.add(e)
    assert len(pos) == len(links)

    def bar(a):
        return tuple(sum(x * basis(-i)[j] for i, x in enumerate(a)) for j in range(6))

    e = (-2, -2, 0, 0, 0, 1)
    f = (-1, 0, 0, -1, 1, 1)
    assert displacements == {e, f, times(-1, e), times(-1, f)}
    assert mul(e, bar(f)) == mul(f, bar(e))


if __name__ == "__main__":
    for a in (110, 240):
        T = list(tables(a))
        if a == 110:
            example(T)
        print(len(T))
        for w, m in T:
            print(*w, *m)
