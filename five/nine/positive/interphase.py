"""Look for a periodic sector pattern admitting transitions between
successive colours via one threshold per variable. The allowed threshold
differences live in the real cubic field, up to common scaling.
"""

from itertools import combinations
from random import Random
from math import gcd
from multiprocessing import Pool
from time import monotonic
from pysat.solvers import Solver
from stripes import basis, add, times, mul, trace
import sys, json


def real(a):
    # a+bar(a) in the basis 1,2cos(40), (2cos(40))^2
    C = [(2, 0, 0), (0, 1, 0)]
    for i in range(4):
        x, y, z = C[-1]
        C.append(add((-z, x + 3 * z, y), times(-1, C[-2])))
    return tuple(sum(x * c[j] for c, x in zip(C, a)) for j in range(3))


def coord(v, n):
    # Tr((1-w) v / 9), using the inverse different when 3 divides n.
    if n % 3:
        return trace(v) % n
    f = trace(add(v, times(-1, mul(v, basis(3)))))
    assert f % 9 == 0
    return (f // 9) % n


def drift(v, n):
    if n % 3:
        return real(v)
    return real(add(v, times(-1, mul(v, basis(3)))))


def graphs(angle, n, beta):
    steps = [basis(i) for i in range(9)]
    if angle == 110:
        steps.extend(times(-1, basis(i - 1)) for i in range(9))
    else:
        steps.extend(basis(i + 6) for i in range(9))
    steps.extend([(0,) * 6] * 3)
    d = [mul(beta, x) for x in steps]
    v = [coord(x, n) for x in d]
    p = [drift(x, n) for x in d]
    zero = (0, 0, 0)

    def slot(h, k):
        return h * 21 + k + 1

    for h in range(n):
        for i in range(3):
            for j in range(i, 9, 3):
                yield [
                    (-slot(h, 18 + i), zero),
                    (slot(h, j), zero),
                    (slot(h, j + 9), zero),
                ]
            for j in ((i - 1) % 3, 9 + (i + 1) % 3):
                yield [
                    (slot((h + v[k]) % n, k), p[k]) for k in (18 + i, j, j + 3, j + 6)
                ]


def checks(m, S, n, clauses):
    G = [[] for i in range(21 * n + 1)]
    for L in clauses:
        changed = [(abs(id0), p) for id0, p in L if 21 * n + abs(id0) in m]
        if not changed:
            continue
        (u, p), (v, q) = changed
        G[u].append((v, add(q, times(-1, p))))
        G[v].append((u, add(p, times(-1, q))))
    z = (0, 0, 0)
    pos = {}
    pred = {}
    new = 0
    for j in range(1, len(G)):
        if not G[j] or j in pos:
            continue
        pos[j] = z
        pred[j] = 0
        Q = [j]
        for a in Q:
            for k, v in G[a]:
                val = add(pos[a], v)
                if k not in pos:
                    pos[k] = val
                    pred[k] = a
                    Q.append(k)
                elif val != pos[k] and k > a:
                    # all these variables changing would force the same
                    # edges and hence the same inconsistent closed walk
                    active = set()
                    for t in (a, k):
                        while t:
                            active.add(t)
                            t = pred[t]
                    S.add_clause([-n * 21 - h for h in sorted(active)])
                    new += 1
    return new


def solve(case):
    tic = monotonic()
    angle, n, beta, limit, loops = case
    clauses = list(graphs(angle, n, beta))
    S = Solver(name="cd19")
    try:
        for L in clauses:
            t = [a for a, v in L]
            S.add_clause(t)
            for a, b in combinations(t, 2):
                S.add_clause([-a, -b])
        # C_h differs from C_(h-1)
        for k in range(1, 21 * n + 1):
            j = (k - 22) % (21 * n) + 1
            p = 21 * n + k
            S.append_formula([[k, j, -p], [-k, -j, -p], [-k, j, p], [k, -j, p]])
        S.add_clause([19])
        S.add_clause([-19 - 21 * (n - 1)])
        cuts = 0
        sol = None
        for h in range(loops):
            S.conf_budget(limit)
            ok = S.solve_limited()
            if not ok:
                break
            M = set(S.get_model())
            new = checks(M, S, n, clauses)
            if not new:
                sol = [
                    sum((21 * i + j + 1 in M) << j for j in range(21)) for i in range(n)
                ]
                break
            cuts += new
            if S.accum_stats()["conflicts"] > limit:
                ok = None
                break
        else:
            ok = None
        return [
            angle,
            n,
            beta,
            ok,
            h + 1,
            cuts,
            S.accum_stats()["conflicts"],
            round(monotonic() - tic, 4),
            sol,
        ]
    finally:
        S.delete()


def tasks(ns, num, limit, loops):
    for n in ns:
        R = Random(99563 + n)
        seen = set()
        for j in range(num * 8):
            if j < 48:
                b = add(basis(j % 9), times((j // 9) - 2, basis(0)))
            elif j % 3 == 0:
                x = tuple(R.randrange(n) for i in range(3))
                v = add(
                    times(x[0], basis(0)),
                    add(
                        times(x[1], add(basis(1), basis(8))),
                        times(x[2], add(basis(2), basis(7))),
                    ),
                )
                b = mul(v, basis(j % 9))
            else:
                b = tuple(R.randrange(n) for i in range(6))
            w = tuple(coord(mul(b, basis(j)), n) for j in range(6))
            if w in seen or gcd(*w, n) > 1:
                continue
            seen.add(w)
            for a in [110, 240]:
                yield a, n, b, limit, loops
            if len(seen) >= num:
                break


if __name__ == "__main__":
    p, c, L, H, *ns = map(int, sys.argv[1:])
    with Pool(p, maxtasksperchild=60) as pool:
        for row in pool.imap_unordered(solve, list(tasks(ns, c, L, H)), chunksize=3):
            print(json.dumps(row), flush=True)
