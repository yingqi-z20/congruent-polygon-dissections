"""Finite torus experiment on the two rays. The projected shifts form
an auxiliary problem. They retain W and S but typically lose other
properties of the true translations.
"""

from itertools import combinations, product
from multiprocessing import Pool
from pysat.solvers import Solver
from shadows import vertices, rot, add, grid, det
import sys, json


def solve(task):
    n, a, h, k, l, sy, budget = task
    v = vertices(h, k, l)
    shifts = grid(v, 1, a)
    sites = list(product(range(n), repeat=2))

    def off(p):
        return (p[0] % n * n + p[1] % n) * 21

    S = Solver(name="cd19")

    def amo(z):
        S.add_clause(z)
        for x, y in combinations(z, 2):
            S.add_clause([-x, -y])

    def same(x, y):
        S.add_clause([-x, y])
        S.add_clause([x, -y])

    for p in sites:
        for j in range(3):
            z = off(p) + 19 + j
            if sy >= 1:
                same(z, off(rot(p)) + 19 + j)
            if sy >= 2:
                same(z, off((p[0] - p[1], -p[1])) + 19 + (-j) % 3)
            for i in range(j, 9, 3):
                amo([-z, off(p) + i + 1, off(p) + i + 10])
            for j0 in ((j - 1) % 3, 9 + (j + 1) % 3):
                amo(
                    [z] + [off(add(p, shifts[w])) + w + 1 for w in range(j0, j0 + 9, 3)]
                )
    S.conf_budget(budget)
    val = S.solve_limited()
    out = [*task, val, S.accum_stats()["conflicts"]]
    if val:
        mask = set(S.get_model())
        hits = [sum(1 << j for j in range(21) if off(p) + j + 1 in mask) for p in sites]
        assert all(
            sum((m >> (j + 18)) & 1 for m in hits) * 5 == 2 * n * n for j in range(3)
        )
        out.append(hits)
    S.delete()
    return out


def tasks(n, sy, budget):
    for a in [110, 240]:
        for h in (0, 1):
            for k, l in product(range(n), repeat=2):
                if h == 0 and k > 1 and n == 5:
                    continue
                v = vertices(h, k, l)
                d = grid(v, 1, a)
                if any(x % n == 0 and y % n == 0 for x, y in d):
                    continue
                if not any(det(x, y) % 5 for x, y in combinations(d, 2)):
                    continue
                yield n, a, h, k, l, sy, budget


if __name__ == "__main__":
    p, n, s, budget = map(int, sys.argv[1:])
    with Pool(p) as q:
        for out in q.imap_unordered(solve, list(tasks(n, s, budget))):
            print(json.dumps(out), flush=True)
