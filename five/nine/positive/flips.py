"""Look for finite changes of an exact Z[r] colouring with frozen exterior.
All coefficients and displacement codes are integral.  This probes local
freedom of the orbit pattern, not a full dissection.
"""

from collections import defaultdict
from itertools import product, combinations
from multiprocessing import Pool
from time import monotonic
import sys, json
from blocks import basis
from stripes import rules
from pysat.solvers import Solver


def disk(R):
    for t in product(range(-R, R + 1), repeat=2):
        a, b = t
        d = max(abs(a), abs(b), abs(a - b))
        if d <= R:
            yield t, d


def region(R):
    L = list(disk(R))
    for (a, x), (b, y), (c, z) in product(L, repeat=3):
        if x + y + z <= R:
            yield (a[0], b[0], c[0], a[1], b[1], c[1])


def test(case):
    angle, layer, c, R, mode, limit = case
    tic = monotonic()
    weights, Z, A = rules(angle)

    def color(p):
        return (c + sum(x * y for x, y in zip(p, weights))) % 5

    tbl = defaultdict(int)
    B = 2 * R + 5

    def pack(p):
        return sum(x * B**k for k, x in enumerate(p))

    V = list(region(R))
    idx = {pack(p): j * 21 + 2 for j, p in enumerate(V)}
    check = len(idx) == len(V)
    assert check
    step = [basis(j) for j in range(9)]
    if angle == 110:
        step.extend([tuple(-b for b in basis(j - 1)) for j in range(9)])
    else:
        step.extend(basis(j + 6) for j in range(9))
    for i in range(3):
        for h in range(5):
            if h in Z[i]:
                tbl[h] |= 1 << (18 + i)
    for (i, h, b), j in A.items():
        dest = (h + sum(x * y for x, y in zip(step[j + 9 * b], weights))) % 5
        tbl[dest] |= 1 << (j + 9 * b)
    dirs = list(map(pack, step))
    delta = [sum(x * y for x, y in zip(v, weights)) for v in step]
    S = Solver(name="cd19")
    S.add_clause([1])

    def fixed(h, i):
        return 1 if (tbl[h % 5] >> i) & 1 else -1

    def slot(k, h, i):
        if k in idx:
            return idx[k] + i
        return fixed(h, i)

    def exactly(L):
        S.add_clause(L)
        for a, b in combinations(L, 2):
            S.add_clause([-a, -b])

    try:
        for v, base in idx.items():
            h = color(V[(base - 2) // 21])
            for i in range(3):
                z = base + 18 + i
                for j in range(i, 9, 3):
                    exactly([-z, base + j, base + j + 9])
                    assert int(fixed(h, 18 + i) > 0) == sum(
                        fixed(h, u) > 0 for u in (j, j + 9)
                    )
                    for u in (j, j + 9):
                        if v - dirs[u] not in idx:
                            S.add_clause([fixed(h, u) * (base + u)])
                for j in ((i - 1) % 3, 9 + (i + 1) % 3):
                    H = range(j, j + 9, 3)
                    exactly([z] + [slot(v + dirs[u], h + delta[u], u) for u in H])
                    assert int(fixed(h, 18 + i) < 0) == sum(
                        fixed(h + delta[u], u) > 0 for u in H
                    )
        if mode == 0:
            S.add_clause([-fixed(c, 18 + layer) * (idx[0] + 18 + layer)])
        else:
            S.add_clause([-fixed(c, j) * (idx[0] + j) for j in range(layer, 18, 3)])
        S.conf_budget(limit)
        val = S.solve_limited()
        ans = [
            *case,
            len(V),
            val,
            S.accum_stats()["conflicts"],
            round(monotonic() - tic, 3),
        ]
        if val:
            model = set(S.get_model())
            changed = []
            for k, p in enumerate(V):
                q = sum(1 << j for j in range(21) if k * 21 + 2 + j in model)
                if q != tbl[color(p)]:
                    changed.append((p, q))
            ans.extend(
                [
                    len(changed),
                    sum((q >> 18) != (tbl[color(p)] >> 18) for p, q in changed),
                ]
            )
            if len(changed) < 250:
                ans.append(changed)
        return ans
    finally:
        S.delete()


def cases(hi, limit):
    for R in range(1, hi + 1):
        for angle in (110, 240):
            for i, c in product(range(1 if angle == 240 else 3), range(5)):
                yield (angle, i, c, R, 0, limit)
                if R <= 5:
                    yield (angle, i, c, R, 1, limit)


if __name__ == "__main__":
    p, n, L = map(int, sys.argv[1:])
    with Pool(p, maxtasksperchild=3) as w:
        for x in w.imap_unordered(test, list(cases(n, L))):
            print(json.dumps(x), flush=True)
