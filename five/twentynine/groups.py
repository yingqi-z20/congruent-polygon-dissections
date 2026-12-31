"""Enumerate every 29-vertex subset supported in an open semicircle with no diameter."""

from collections import defaultdict


def choices():
    forms = defaultdict(set)
    for e in (0, 1):
        for start in range(29):
            # A semicircle contains at most 15 vertices. Its two extreme
            # vertices at separation 14 would give a diameter, leaving 14.
            for raw in range(1, 1 << 14, 2):
                m = (raw << start) % ((1 << 29) - 1)
                if m & (1 | (e << 28)) or not m & ((1 << 14) | (1 << (15 - e))):
                    continue
                Y = tuple(
                    j
                    for j in range(e, 29 + e, 2)
                    if not (m >> (j // 2) | m >> ((58 - j) % 58 // 2)) & 1
                )
                J = Y[-1]
                if J > 24 - 3 * e:
                    continue
                X = tuple(2 * i + e for i in range(29) if m >> i & 1)
                d, ell = (X[-1] - X[0]) // 2, (X[-1] + X[0]) // 2
                if not 13 - J // 2 <= d <= 13:
                    raise ValueError(X)
                forms[J, d, ell].add((X, Y))
    return forms


def vertices(direct=False):
    if direct:
        raise ValueError("mixed case only")
    forms = choices()
    grouped = defaultdict(set)
    for (J, d, ell), family in forms.items():
        B = tuple(sorted(set.intersection(*(set(x) for x, y in family))))
        A = tuple(sorted(set.intersection(*(set(y) for x, y in family))))
        opts = []
        for j in range(J % 2, 29 + J % 2, 2):
            pair = {j, (58 - j) % 58}
            if j in A or pair.intersection(B):
                continue
            g = tuple(sorted(i for i in pair if any(i in x for x, y in family)))
            allow = any(j in y for x, y in family)
            for x, y in family:
                if not (allow and j in y or pair.intersection(x)):
                    raise ValueError(x, y)
            opts.extend([j, int(allow), len(g), *g])
        grouped[J, d].add((B, A, tuple(opts)))
    if (len(grouped), len(forms), sum(map(len, forms.values()))) != (157, 993, 85952):
        raise ValueError("counts differ")
    return grouped


if __name__ == "__main__":
    x = vertices()
    print(
        "groups",
        len(x),
        "families",
        sum(map(len, x.values())),
        "subsets",
        sum(map(len, choices().values())),
    )
