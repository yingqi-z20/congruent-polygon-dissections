"""Cross-check 反射轴.md by row reduction over F_2 and exact integer row sums."""

from collections import Counter

from check_axes import patterns, read_rows


def kernel(h, a, b, d):
    width = h // 2 + 2
    eqs = [0] * h
    for i in range(width):
        for j in (i, i + a, i - b):
            eqs[j % h] ^= 1 << i
        for j in (i - d, i - d - a, i - d + b):
            eqs[j % h] ^= 1 << (width + i)
    pivots = {}
    for u in eqs:
        while u:
            i = u.bit_length() - 1
            if i not in pivots:
                pivots[i] = u
                break
            u ^= pivots[i]
    free = sorted(set(range(2 * width)) - pivots.keys())
    assert len(free) == 6
    for j in range(1 << len(free)):
        x = sum(1 << v for i, v in enumerate(free) if j & (1 << i))
        for i in sorted(pivots):
            x |= ((x & pivots[i]).bit_count() & 1) << i
        assert not any((x & u).bit_count() & 1 for u in eqs)
        yield x & ((1 << width) - 1), x >> width


def solutions(h, a, b, d):
    for p, r in kernel(h, a, b, d):
        if not (p | r) & 1:
            continue
        mark = []
        for j in range(h):
            left = (
                ((p >> ((j - a) % h)) & 1)
                + ((p >> ((j + b) % h)) & 1)
                + ((r >> ((j + d) % h)) & 1)
            )
            right = (
                ((r >> ((j + a + d) % h)) & 1)
                + ((r >> ((j - b + d) % h)) & 1)
                + ((p >> j) & 1)
            )
            if left != right or left > 1:
                break
            if left:
                mark.append(j)
        else:
            yield p, r, tuple(mark)


def main():
    if not __debug__:
        raise ValueError("Assertions required")
    rows = read_rows()
    count = Counter()
    for row in rows:
        data = tuple(map(int, row.split()[:4]))
        result = set(solutions(*data))
        direct = {
            (sum(1 << i for i in p), sum(1 << i for i in r), tuple(sorted(g)))
            for p, r, g in patterns(row)
        }
        assert result and direct == result, data
        count[len(result)] += 1
    print("groups", len(rows), "dimension 6", "binary vectors", 64 * len(rows))
    print("groups by pattern count", sorted(count.items()))
    print("matching patterns", sum(i * n for i, n in count.items()))


if __name__ == "__main__":
    main()
