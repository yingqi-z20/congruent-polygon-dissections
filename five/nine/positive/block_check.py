"""Verify two finite 45-site patches. Pure Python, independent of the SAT code.

A tilelet (b,j,x) denotes S^b r^(-j)(B+t*x). All six-tuples below
represent elements of Z[r] in the power basis. See 局部拼块.md.
"""

import json
from collections import Counter
from pathlib import Path


def shift(x, j, s=1):
    """Add s*r**j, reducing via r^6+r^3+1=0."""
    v = list(x) + [0] * 3
    v[j % 9] += s
    for k in range(8, 5, -1):
        v[k - 3] -= v[k]
        v[k - 6] -= v[k]
    return tuple(v[:6])


def verify(angle):
    data = Path(__file__).with_name(f"block{angle}.json")
    rows, edges = json.loads(data.read_text())
    Z = [(i, tuple(x)) for i, x in rows]
    assert len(Z) == len(set(Z)) == 18 and len(edges) == 27
    assert all(len(x) == 6 and all(type(t) is int for t in x) for i, x in Z)
    assert Counter(i for i, x in Z) == Counter({0: 6, 1: 6, 2: 6})
    # bar(t)/t = sign * r^d.
    sign, d = {110: (-1, -1), 240: (1, 6)}[angle]
    Y, F, uses = [], [], []
    graph = [set() for _ in Z]
    direct = Counter()
    for a, k, b, l in edges:
        assert all(type(h) is int for h in (a, k, b, l))
        assert 0 <= a < 18 and 0 <= b < 18 and 0 <= k < 3 and 0 <= l < 3
        graph[a].add(b)
        graph[b].add(a)
        direct[a] += 1
        uses.extend([(a, k), (b, l)])
        i, x = Z[a]
        j, v = Z[b]
        p, q = i + 3 * k, j + 3 * l
        assert (p + 1) % 3 == (q - 1) % 3
        y = shift(x, p, -1)
        assert y == shift(v, q + d, -sign)
        Y.append(((p + 1) % 3, y))
        F.extend([(0, (p + 1) % 9, y), (1, (q - 1) % 9, y)])
    assert len(set(uses)) == 54 and len(set(F)) == 54
    assert Counter(i for i, x in Y) == Counter({0: 9, 1: 9, 2: 9})
    assert len(set(Y + Z)) == 45
    connected = {0}
    for _ in range(len(Z)):
        connected |= set().union(*(graph[a] for a in connected))
    assert len(connected) == 18
    mixed = sum(0 < direct[a] < 3 for a in connected)
    assert mixed == {110: 12, 240: 18}[angle]

    # Compute the images themselves. The numerical size of B and t
    # is irrelevant to this equality of the two lists of affine maps.
    expected = Counter(
        (b, i + 3 * k, x) for i, x in Y + Z for k in range(3) for b in range(2)
    )
    actual = Counter()
    for b, j, x in F:
        for k in range(3):
            actual[b, (j + (2 * b - 1) * 3 * k) % 9, x] += 1
        h = (j + 2 * b - 1) % 9
        z = shift(x, h + d, sign) if b else shift(x, h)
        actual[b, h, z] += 1
        actual[1 - b, h, z] += 1
    assert actual == expected and len(actual) == 270
    assert all(n == 1 for n in actual.values())
    # Upper bound on |x| and hence a lower bound on |x-x'| by the norm.
    bound = max(sum(map(abs, x)) for i, x in Y + Z)
    assert bound <= 16
    print(angle, "Z=18 Y=27 connected=1 mixed=", mixed, "54 x 5 = 270, height", bound)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    verify(110)
    verify(240)
