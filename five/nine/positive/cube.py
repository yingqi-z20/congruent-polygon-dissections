"""Attempt a simultaneous change of status on eight vertices of the
translation lattice. On each honeycomb the changes occur in pairs.
Tests share all outside stubs and the other statuses.
"""

import sys, json, time
from multiprocessing import Pool
from itertools import product, combinations
from blocks import basis
from pysat.solvers import Solver


def window(angle, rot, depth, near):

    def pack(p):
        return sum(a * 101**j for j, a in enumerate(p))

    base = [pack(basis(j)) for j in range(9)]
    dirs = base + (
        [-base[k - 1] for k in range(9)] if angle == 110 else base[6:] + base[:6]
    )

    def delta(j):
        return base[j] - dirs[j + 9]

    D = [delta(j) - delta((j + 3) % 9) for j in range(9)]
    vec = [D[i + 3 * k] for i, k in enumerate(rot)]
    ch = {
        sum(v * b for v, b in zip(vec, q)): (-1) ** sum(q)
        for q in product(range(2), repeat=3)
    }
    assert len(ch) == 8

    def groups(x):
        p, i, kind = x
        if kind < 2:
            for j in range(i + kind * 9, 9 + i + kind * 9, 3):
                yield (p + dirs[j], i, j % 9 // 3 + 2), (p + dirs[j], j)
        else:
            for b in (0, 1):
                j = i + (kind - 2) * 3 + b * 9
                yield (p - dirs[j], i, b), (p, j)

    seeds = set()
    for p in ch:
        for h in range(2, 5):
            seeds.add((p, 0, h))
        seeds.add((p, 1, 1))
        seeds.add((p, 2, 0))
    inside = seeds.copy()
    act = set()
    for d in range(depth):
        new = set()
        for x in seeds:
            for y, h in groups(x):
                act.add(h)
                if y not in inside:
                    new.add(y)
        seeds = new
        inside.update(new)
    # one test site is a point and a layer
    inner = {(p, (i + 1 - 2 * k) % 3 if k < 2 else i) for p, i, k in inside}

    def incidence(p, i):
        for k in range(i, 9, 3):
            for j in (k, k + 9):
                yield (p - dirs[j], (i + (1 if j < 9 else -1)) % 3)
        for i0 in ((i - 1) % 3, 9 + (i + 1) % 3):
            for j in range(i0, i0 + 9, 3):
                yield (p + dirs[j], j % 3)

    for _ in range(near):
        inner.update(set(u for p, i in inner for u in incidence(p, i)))
    return dirs, ch, act, inner


def solve(case):
    angle, rot, depth, near, limit = case
    t = time.monotonic()
    dirs, ch, act, inner = window(angle, rot, depth, near)
    ids = {}

    def edge(p, k, s):
        return ids.setdefault((p, k, s if (p, k) in act else 0), len(ids) + 1)

    def z(p, i, s):
        v = ids.setdefault((p, i + 18, 0), len(ids) + 1)
        return -v if s and (i == 0 and p in ch) else v

    def one(L):
        S.add_clause(L)
        for a, b in combinations(L, 2):
            S.add_clause([-a, -b])

    S = Solver(name="cd19")
    try:
        for p, c in ch.items():
            S.add_clause([c * z(p, 0, 0)])
        for p, i in sorted(inner):
            for s in (0, 1):
                Z = z(p, i, s)
                for k in range(i, 9, 3):
                    if not s or Z < 0 or (p, k) in act or (p, k + 9) in act:
                        one([-Z, edge(p, k, s), edge(p, k + 9, s)])
                for i0 in ((i - 1) % 3, 9 + (i + 1) % 3):
                    L = [(p + dirs[j], j) for j in range(i0, i0 + 9, 3)]
                    if not s or Z < 0 or any(h in act for h in L):
                        one([Z] + [edge(q, j, s) for q, j in L])
        S.conf_budget(limit)
        val = S.solve_limited()
        rec = [
            *case,
            len(inner),
            len(act),
            len(ids),
            val,
            S.accum_stats()["conflicts"],
            round(time.monotonic() - t, 3),
        ]
        if val:
            m = set(S.get_model())
            changes = [
                (p, k, int(edge(p, k, 0) in m))
                for p, k in sorted(act)
                if (edge(p, k, 0) in m) != (edge(p, k, 1) in m)
            ]
            rec.append(len(changes))
            if len(changes) < 200:
                rec.append(changes)
        return rec
    finally:
        S.delete()


def tasks(maxd, near, limit):
    for d in range(2, maxd + 1):
        for angle in (240, 110):
            for b, c in product(range(3), repeat=2):
                if angle == 240 and (b or c):
                    continue
                yield angle, (0, b, c), d, near, limit


if __name__ == "__main__":
    p, maxd, near, L = map(int, sys.argv[1:])
    with Pool(p, maxtasksperchild=2) as pool:
        for x in pool.imap_unordered(solve, list(tasks(maxd, near, L))):
            print(json.dumps(x), flush=True)
