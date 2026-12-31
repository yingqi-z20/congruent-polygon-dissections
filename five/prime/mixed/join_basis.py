"""Combine complete half_basis runs. Check coverage by a divisor count."""

import argparse
import re
from collections import Counter
from functools import lru_cache
from math import gcd
from pathlib import Path

ROW = re.compile(
    r"h (\d+) pass (\d+) total (\d+) open 0 groups (\d+) cases (\d+) "
    r"calls (\d+) visits (\d+) limits 0"
)


@lru_cache(None)
def groups(h):
    """Count a<b by the sum a+b, subtracting all possible common factors."""
    assert h % 6 == 0
    all_pairs = 0
    for residue in (1, 5):
        # a=6i+r, b=6j+r with 0<=i<j.  There are ceil(t/2) such i for i+j=t.
        for t in range(1, (h - 1 - 2 * residue) // 6 + 1):
            if (3 * (6 * t + 2 * residue)) % h:
                all_pairs += (t + 1) // 2
    return all_pairs - sum(
        groups(h // d) for d in range(5, h // 6 + 1) if h % d == 0 and gcd(d, 6) == 1
    )


def piece(log):
    text = log.read_text()
    data = log.with_suffix(".lst").read_text()
    assert text.endswith("\n") and (not data or data.endswith("\n"))
    rows = data.splitlines()
    counts = Counter(int(line.split()[0]) for line in rows)
    first, last = 0, 0
    cum = (0, 0, 0, 0, 0)
    results = []
    for line in text.splitlines():
        q = ROW.fullmatch(line)
        assert q, (log, line)
        h, passed, *values = map(int, q.groups())
        if not first:
            first = h
        assert 18 <= h and h % 6 == 0 and (not last or h == last + 6)
        last = h
        delta = tuple(x - y for x, y in zip(values, cum))
        n, g, c, u, v = delta
        assert passed == n == counts.pop(h, 0)
        assert g == groups(h) and c == g * h
        assert 0 <= n <= u <= c and 2 * n <= v <= 4 * u
        results.append((h, delta))
        cum = values
    assert first and not counts
    return first, last, rows, results


def merge(paths, end):
    steps = sorted(map(piece, paths))
    witnesses, summary = [], []
    next_h = 18
    n = g = c = u = v = 0
    for start, stop, rows, data in steps:
        assert start == next_h
        next_h = stop + 6
        witnesses.extend(rows)
        for h, (dn, dg, dc, du, dv) in data:
            n, g, c, u, v = n + dn, g + dg, c + dc, u + du, v + dv
            summary.append(
                f"h {h} pass {dn} total {n} open 0 groups {g} cases {c} "
                f"calls {u} visits {v} limits 0"
            )
    assert next_h == end + 6 and n == len(witnesses)
    keys = [tuple(map(int, s.split(maxsplit=4)[:4])) for s in witnesses]
    assert len(set(keys)) == n
    print("ranges", [(a, b) for a, b, *_ in steps])
    print(summary[-1])
    return "\n".join(witnesses) + "\n", "\n".join(summary) + "\n"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--max-h", required=True, type=int)
    p.add_argument("--out", required=True, type=Path, help="New file prefix")
    p.add_argument("logs", type=Path, nargs="+")
    args = p.parse_args()
    if not __debug__:
        raise ValueError("Assertions required")
    table, summary = merge(args.logs, args.max_h)
    for name, content in [(".lst", table), (".log", summary)]:
        path = args.out.with_suffix(name)
        if path.exists():
            assert path.read_text() == content
        else:
            with path.open("x") as dest:
                dest.write(content)


if __name__ == "__main__":
    main()
