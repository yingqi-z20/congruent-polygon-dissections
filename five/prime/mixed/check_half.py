"""Validate the surviving pair of Boolean assignments and half-circle identities."""

from collections import Counter
from math import gcd
from pathlib import Path
import argparse
import re


def poly(a, b):
    if max(len(a), len(b)) > 200:
        # Encode the coefficients in base 2^16. No carry is possible.
        assert min(len(a), len(b)) < 65536

        def pack(c):
            x = bytearray(2 * max(c) + 1)
            for i in c:
                x[2 * i] = 1
            return int.from_bytes(x, "little")

        x = pack(a) * pack(b)
        data = x.to_bytes(2 * (max(a) + max(b) + 1), "little")
        return Counter(
            {i // 2: v + 256 * data[i + 1] for i, v in enumerate(data) if i % 2 == 0}
        )
    out = Counter()
    for i in a:
        for j in b:
            out[i + j] += 1
    return out


def proof(h, a, b, d, sg, chosen):
    k = h // 2
    p = {j // 2 for j in chosen if j % 2 == 0}
    m = {j // 2 for j in chosen if j % 2}
    assert len(chosen) == len(p) + len(m) and len(p) == len(m)
    assert 0 in p and all(0 <= s < h for s in p | m)
    left = list(m) + [(i + s) % h for i in p for s in (a, -b)]
    right = list(p) + [(i + s) % h for i in m for s in (-a, b)]
    assert set(left) == set(right) and len(set(left)) == len(left)
    P = {i * sg % h for i in p}
    t = d if sg > 0 else d + 1
    M = {(i + t) * sg % h for i in m}
    assert max(P) < k and max(M) < k
    assert M == {max(M) - i for i in P}
    winding, rem = divmod(sum(M) - sum(P) - sg * (2 * (a - b) + t) * len(P), h)
    assert rem == 0
    return P, M, winding


def witness(row):
    h, a, b, d, n, *cols = map(int, row.split())
    assert (
        0 < a < b
        and a + b < h
        and a % 6 in (1, 5)
        and (a - b) % 6 == 0
        and gcd(h, a, b) == 1
        and 3 * (a + b) % h
        and 0 <= d < h
    )
    assert 0 < n < len(cols) and 0 < cols[n] == len(cols) - n - 1
    P, R, x = proof(h, a, b, d, 1, cols[:n])
    Q, S, y = proof(h, a, b, d, -1, cols[n + 1 :])
    F, G = poly(P, Q), poly(R, S)
    z = F[1] - G[0]
    assert z in (1, 2)
    seq = [1, z, z - 1, -1, -z, 1 - z]
    assert all(F[j] - G[j - 1] == seq[j % 6] for j in range(h))
    assert max(R) + max(S) == h + z - 4
    assert x * len(Q) + y * len(P) == z
    return (h, a, b, d), z


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path)
    parser.add_argument("log", type=Path)
    parser.add_argument("--max-h", type=int, default=600)
    args = parser.parse_args()
    if not __debug__:
        raise ValueError("Assertions required")
    seen = set()
    by_h, types, diff = Counter(), Counter(), Counter()
    for row in args.table.read_text().splitlines():
        q, z = witness(row)
        h, a, b, d = q
        assert 18 <= h <= args.max_h and h % 6 == 0 and q not in seen
        seen.add(q)
        by_h[h] += 1
        types[z] += 1
        diff[b - h // 2] += 1
    count = groups = cases = 0
    lines = args.log.read_text().splitlines()
    assert args.max_h % 6 == 0 and len(lines) == args.max_h // 6 - 2
    for h, line in zip(range(18, args.max_h + 1, 6), lines):
        n = sum(
            1
            for a in range(1, h // 2)
            if gcd(a, 6) == 1
            for b in range(a + 1, h - a)
            if (b - a) % 6 == 0 and gcd(h, a, b) == 1 and 3 * (a + b) % h
        )
        groups += n
        cases += n * h
        count += by_h[h]
        assert re.fullmatch(
            f"h {h} pass {by_h[h]} total {count} open 0 groups {groups} cases {cases}"
            + r" calls \d+ visits \d+ limits \d+",
            line,
        )
    assert count == len(seen)
    print("orders", len(lines), "groups", groups, "cases", cases, "survivors", count)
    print("z", sorted(types.items()))
    print("b-h/2", sorted(diff.items()))


if __name__ == "__main__":
    main()
