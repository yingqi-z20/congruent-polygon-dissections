"""Independent exhaustive labelling of the proposal trees, without geometry."""

import argparse
from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path


def local():
    # Each row contains the 15 edge labels at this vertex, then 3 membership bits.
    rows = []
    base = 0
    for q in product(range(2), repeat=6):
        n = sum(q[:3])
        if n != sum(q[3:]) or n > 1:
            continue
        for t in product(range(2), repeat=6):
            L = tuple(n - i + j for i, j in zip(q, t))
            if max(L) > 1 or L[:3] != L[3:]:
                continue
            base += 1
            pairs = tuple((q[k], q[3 + k], t[k], t[3 + k]) for k in range(3))
            for w in product(range(2), repeat=6):
                P = tuple(i + j + h for i, j, h in zip(L, w, w[3:]))
                if max(P) <= 1:
                    rows.append(q + w + pairs + P)
    assert base == 20
    return tuple(rows)


ROWS = local()


@lru_cache(maxsize=100_000)
def send(beta, edge, constraints):
    # edge=-1 at the root. A child returns labels in its parent's coordinates.
    possible = set()
    for row in ROWS:
        if any(row[i] not in allowed for i, allowed in constraints):
            continue
        if edge == -1:
            return True
        if edge < 6:
            possible.add(row[edge + 6])
        elif edge < 12:
            possible.add(row[edge - 6])
        else:
            p, m, v, w = row[edge]
            possible.add((w, v, m, p) if beta else (v, w, p, m))
    return frozenset(possible)


def replay(line, sides):
    n, beta, a, x, y, count, *obs = map(int, line.split())
    H = 2**22
    assert sides == n and beta in (0, 1) and 0 < count <= 3000
    assert 0 <= a <= H and max(abs(x), abs(y)) <= 3 * H
    assert len(obs) == 4 * count
    tree = {(): {}}
    for word, k, inside, normal in zip(*[iter(obs)] * 4):
        assert 0 <= word < 16**9 and 0 <= k < 3
        assert inside in (0, 1) and 0 <= normal < sides
        path = ()
        for c in format(word, "x") if word else "":
            assert c != "0"
            path += (int(c, 16) - 1,)
            tree.setdefault(path, {})
        assert k + 15 not in tree[path]
        tree[path][k + 15] = frozenset([inside])
    for path in sorted(tree, reverse=True):
        possible = send(
            beta, path[-1] if path else -1, tuple(sorted(tree[path].items()))
        )
        if not path:
            assert not possible
            break
        tree[path[:-1]][path[-1]] = possible
    return beta, count, len(tree), max(map(len, tree))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sides", type=int)
    parser.add_argument("file", type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("assertions required")
    counts = [Counter(), Counter()]
    for line in args.file.read_text().splitlines():
        b, n, vertices, d = replay(line, args.sides)
        u = counts[b]
        u.update(dict(rows=1, observations=n, vertices=vertices))
        u["deepest"] = max(d, u["deepest"])
    assert sum(u["rows"] for u in counts)
    print("local patterns", len(ROWS))
    for b, u in enumerate(counts):
        print(args.sides, b, *[f"{k}={v}" for k, v in sorted(u.items())])


if __name__ == "__main__":
    main()
