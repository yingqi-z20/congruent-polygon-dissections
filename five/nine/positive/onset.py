"""Look for the first/last changes of a finite seam between five-colour tables.
One selector per false literal says that it becomes true at the first jump
of that clause. Solve the implied difference constraints by learning cycles.
"""

from itertools import combinations
from multiprocessing import Pool
import json, sys, time
from seams import values, tables
from pysat.solvers import Solver


def clauses(a, w, m):
    v = w + tuple((-x - y) % 5 for x, y in zip(w[:3], w[3:]))
    v += tuple(-v[j - 1] for j in range(9)) if a == 110 else v[6:] + v[:6]

    def bit(h, j):
        return bool((m[h % 5] >> j) & 1)

    for h in range(5):
        for i in range(3):
            for j in range(i, 9, 3):
                yield [
                    (h * 21 + k, bit(h, k) == s, -1)
                    for k, s in ((18 + i, 0), (j, 1), (9 + j, 1))
                ]
            for j in ((i - 1) % 3, 9 + (i + 1) % 3):
                yield [
                    (((h + d) % 5) * 21 + k, bit(h + d, k), l)
                    for k, d, l in [(18 + i, 0, -1)]
                    + [(k, v[k], k) for k in range(j, j + 9, 3)]
                ]


def cycles(links, model, sign):
    adj = [[] for _ in range(105)]
    for i, j, v, r in links:
        if r in model:
            adj[i].append((j, v * sign, r, 0))
            adj[j].append((i, -v * sign, r, 0))
        elif j + 1 in model:
            adj[i].append((j, v * sign + 1, j + 1, -r))
    # Longest paths in a graph. Detect positive cycles through parent chains.
    val = [0] * 105
    par = [None] * 105
    D = list(range(105))
    while D:
        N = set()
        for i in D:
            for j, v, r, h in adj[i]:
                u = val[i] + v
                if u > val[j]:
                    par[j] = (i, r, h)
                    val[j] = u
                    k = i
                    while k != j and par[k] is not None:
                        k = par[k][0]
                    if k == j:
                        L = set()
                        while True:
                            k, b, z = par[k]
                            L.add(-b)
                            if z:
                                L.add(-z)
                            if k == j:
                                return sorted(L)
                    N.add(j)
        D = sorted(N)
    return None


def solve(a, w, m, n, shift, limit):
    U, err = values(n, w)
    u = U + (tuple(-U[j - 1] for j in range(9)) if a == 110 else U[6:] + U[:6]) + (0,)
    links = []
    S = Solver(name="cd19")
    r = 105
    try:
        for row in clauses(a, w, m):
            ((i, y, h),) = [t for t in row if t[1]]
            opts = []
            for j, b, k in row:
                if b:
                    continue
                r += 1
                opts.append(r)
                links.append((i, j, u[k] - u[h], r))
                S.append_formula([[-r, j + 1], [-j - 1, i + 1]])
            S.add_clause([-i - 1] + opts)
            for j, k in combinations(opts, 2):
                S.add_clause([-j, -k])
        # A path from m to its shift, possibly changing extra variables.
        for j in range(105):
            if ((m[j // 21] ^ m[(j // 21 + shift) % 5]) >> (j % 21)) & 1:
                S.add_clause([j + 1])
        for steps in range(limit):
            if not S.solve():
                return False, steps, None
            M = set(S.get_model())
            z = cycles(links, M, 1)
            if z is None:
                # The set that changed is unchanged by reversing the path.
                # The last selectors need a separate SAT problem.
                return True, steps, sorted(j for j in M if j > 0)
            S.add_clause(z)
        return None, limit, None
    finally:
        S.delete()


def task(case):
    a, j, w, m, n, s, limit = case
    tic = time.monotonic()
    val, cuts, sol = solve(a, w, m, n, s, limit)
    return [a, j, n, s, val, cuts, round(time.monotonic() - tic, 4), sol]


def jobs(n, s, lim, step):
    for a in (110, 240):
        for j, (w, m) in enumerate(tables(a)):
            if j % step == 0:
                yield a, j, w, m, n, s, lim


if __name__ == "__main__":
    p, n, s, lim, step = map(int, sys.argv[1:])
    with Pool(p, maxtasksperchild=250) as pool:
        for row in pool.imap_unordered(task, list(jobs(n, s, lim, step)), chunksize=5):
            print(json.dumps(row), flush=True)
