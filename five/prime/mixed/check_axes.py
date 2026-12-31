"""Exact replay of the reflection-axis exclusion in 反射轴.md."""

import argparse
from collections import Counter
from fractions import Fraction as F
from math import gcd
from pathlib import Path

from check_half import proof, witness

RECORDS = Path(__file__).resolve().parents[3] / "复核记录/素数边"


def columns(P, R, Q, S, T):
    """All nonzero Boolean polynomial vectors N(U,V) of degree at most T."""
    a, b = T - max(R), T - 1 - max(S)
    assert max(P) <= max(R) and max(Q) <= max(S)
    assert 0 in P and 0 in Q
    C, D = [0] * (T + 1), [0] * (T + 1)

    def visit(i):
        if i > max(a, b):
            if C[0] + D[0] and all(z in (0, 1) for z in C + D):
                yield (
                    {j for j, x in enumerate(C) if x},
                    {j for j, x in enumerate(D) if x},
                )
            return

        # At i the diagonal of N(0) is (1,1) and the upper right entry is 0.
        for u in (-C[i], 1 - C[i]):
            if u and i > a:
                continue
            if u:
                for j in P:
                    C[i + j] += u
                for j in R:
                    D[i + j] += u
            for v in (-D[i], 1 - D[i]):
                if v and i > b:
                    continue
                if v:
                    for j in S:
                        C[i + 1 + j] += v
                    for j in Q:
                        D[i + j] += v
                yield from visit(i + 1)
                if v:
                    for j in S:
                        C[i + 1 + j] -= v
                    for j in Q:
                        D[i + j] -= v
            if u:
                for j in P:
                    C[i + j] -= u
                for j in R:
                    D[i + j] -= u

    yield from visit(0)


def patterns(row):
    (h, a, b, d), z = witness(row)
    assert z == 1 and h % 6 == 0 and h >= 18
    n, *values = map(int, row.split()[4:])
    P, R, _ = proof(h, a, b, d, 1, values[:n])
    Q, S, _ = proof(h, a, b, d, -1, values[n + 1 :])
    for C, D in columns(P, R, Q, S, h // 2 + 1):
        M = {(i - d) % h for i in D}
        left = [*M, *((i + j) % h for i in C for j in (a, -b))]
        right = [*C, *((i + j) % h for i in M for j in (-a, b))]
        assert sorted(left) == sorted(right) and C and D and len(C) == len(D)
        if len(set(left)) < len(left):
            continue
        B = sorted(left)
        gaps = {v: (v - B[i - 1]) % h for i, v in enumerate(B)}
        assert sum(gaps.values()) == h
        yield C, D, gaps


def constant_checks():
    # The Taylor polynomials with 8 and 9 as last index give rigorous bounds.
    low, high = F(314159, 100000), F(314160, 100000)

    def series(x, last):
        s = v = F(1)
        for i in range(1, last + 1):
            v *= -(x * x) / ((2 * i - 1) * (2 * i))
            s += v
        return s

    def cos_lo(u):
        return series(high * u, 9)

    def cos_hi(u):
        return series(low * u, 8)

    assert high**2 < 10 * (1 - (high / 54) ** 2 / 6) ** 2
    v = F(51, 50)
    assert (1 - (high / 54) ** 2 / 2) * v * (1 - (v * high / 18) ** 2 / 6) > 1
    for h, G, e, ratio, B in (
        (18, 4, F(2, 3), F(25, 51), F(119, 16)),
        (24, 4, F(3, 5), F(25, 69), F(8)),
        (24, 4, F(3, 5), F(40, 66), F(10)),
        (30, 5, F(2, 3), F(10, 21), F(3 * 30, 8)),
    ):
        C = cos_lo(F(G, h))
        assert C > ratio + cos_hi(B / h)
        assert 2 * e * C * (1 - (e * high / h) ** 2 / 6) > 1
        assert C > high / (2 * h)


def nearest(h, s):
    """Upper bound on (1-cos(pi/p))/c from either adjacent occupied position."""
    q = gcd(h, s)
    return F(5 * s * (3 * s + 2), 3 * q * (h - q))


def distances(gaps):
    B = sorted(gaps)
    return {v: min(gaps[v], gaps[B[(i + 1) % len(B)]]) for i, v in enumerate(B)}


def contacts(data, pats, side, lo, hi):
    """An outer cover for nonnegative Y vertex angles, in units of 2*pi/h."""
    h, _a, _b, d = data
    assert h in (18, 24)
    k = h // 2
    slack = (F(2, 3) if h == 18 else F(3, 5)) * min(hi, 1 - lo, F(1, 2))
    cover = []
    ratio = 0
    for C, D, gaps in pats:
        near = distances(gaps)
        for i in gaps:
            # At this root B_i becomes B_0. All shifts are -i modulo h.
            base = F(k + d, 2) + i + k * side
            left = base - slack + max(lo / 2 - min(C), -hi / 2 - min(D))
            right = base + k + slack + min(hi / 2 - max(C), -lo / 2 - max(D))
            cap = F(gaps[i], 2)
            for j in range(-int(right // h), int((cap - left) // h) + 1):
                l, r = max(0, left + j * h), min(cap, right + j * h)
                if l <= r:
                    cover.append((l, r))
                    if l <= F(1, 6):
                        ratio = max(ratio, nearest(h, near[i]))
    y = F(0)
    for l, r in sorted(cover):
        if l > y + F(1, 3):
            break
        y = max(y, r)
    return ratio, min(y + F(1, 3), max(F(5, 6), 3 * y / 2))


def rays(data, lo, hi, bound, extra):
    h, a, b, d = data
    k = h // 2
    err = F(51, 50)
    for sign in (-1, 1):
        cover = []
        for m in (-a, b):
            start, end = sorted((sign * (m - d - lo), sign * (m - d - hi)))
            start %= h
            end = start + hi - lo
            assert 0 <= start < end <= h
            for l, r in ((start - err, end), (start - h, end - h + err)):
                lower = max(bound - l, (k - l) / 2)
                upper = min(2 * h - bound - r, (3 * k - r) / 2)
                if lower <= upper:
                    cover.append((lower, upper))
        y = k - F(1, 3)
        for l, r in sorted(cover):
            if l > y:
                break
            y = max(y, r)
        assert y >= k + extra, (data, sign, lo, hi, bound, extra, y)


def read_rows():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path)
    args = parser.parse_args()
    table = args.table or RECORDS / "混合半圈清单.txt"
    rows = table.read_text().splitlines()
    assert rows and (args.table or len(rows) == 173)
    return rows


def main():
    if not __debug__:
        raise ValueError("Assertions required")
    constant_checks()
    seen = set()
    gaps = Counter()
    cases = skipped = 0
    for row in read_rows():
        data = tuple(map(int, row.split()[:4]))
        h, _a, _b, _d = data
        assert data not in seen
        seen.add(data)
        pats = list(patterns(row))
        assert pats
        for C, D, L in pats:
            g = max(L.values())
            assert g <= (4 if h <= 24 else 5), (data, g)
            gaps[g] += 1
        if h >= 30:
            assert all(
                nearest(h, s) <= F(10, 21)
                for C, D, L in pats
                for s in set(distances(L).values())
            )
            rays(data, F(0), F(1), F(3 * h, 8), F(17, 3))
            cases += 1
            continue

        for side in (0, 1):
            for j in range(64):
                lo, hi = F(j, 64), F(j + 1, 64)
                ratio, end = contacts(data, pats, side, lo, hi)
                if not ratio:
                    skipped += 1
                    continue
                if h == 18:
                    assert ratio <= F(25, 51)
                    bound = F(119, 16)
                elif ratio <= F(25, 69):
                    bound = F(8)
                else:
                    assert ratio <= F(40, 66)
                    bound = F(10)
                rays(data, lo, hi, bound, 2 * end)
                cases += 1
    print(
        "groups",
        len(seen),
        "patterns",
        sum(gaps.values()),
        "by gap",
        sorted(gaps.items()),
    )
    print(
        "no nearest contact", skipped, "axis cases", cases, "signs", cases * 2, "open 0"
    )


if __name__ == "__main__":
    main()
