"""Small *actual* 3+2 orbits with finite support, in Z[r].
Model on the three rotation phases. A slot pair is one selected
source (layer i+1) serving targets in layers i, i+2.
The outside of the block is left empty.
"""

from collections import defaultdict
from itertools import combinations
import sys, json, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

zero = (0,) * 6


def basis(i):
    k = i % 9
    if k < 6:
        return tuple(int(j == k) for j in range(6))
    return tuple(-int((k - j) % 3 == 0) for j in range(6))


def add(x, y, sign=1):
    return tuple(a + sign * b for a, b in zip(x, y))


def moves(i, k, b, s):
    # t/|t|=exp(10 i*deg), t scaled to 1, conjugate ratio s*r^b
    a = basis(i + 3 * k)
    t = tuple(s * x for x in basis(i + 3 * k + b))
    for l in range(3):
        j = (i + 2) % 3
        d = add(tuple(s * x for x in basis(j + 3 * l + b)), a, -1)
        yield j, l, d, (i + 1) % 3, tuple(-x for x in a)
        j = (i + 1) % 3
        d = add(basis(j + 3 * l), t, -1)
        yield j, l, d, (i + 2) % 3, tuple(-x for x in t)


def graph(theta, depth):
    assert theta % 10 == 0
    b = (-5 * (theta // 10)) % 9
    s = (-1) ** (theta // 10)
    trans = {(i, k): list(moves(i, k, b, s)) for i in range(3) for k in range(3)}
    nodes = {(0, zero): 1}
    frontier = [(0, zero)]
    for d in range(depth):
        hh = []
        for i, x in frontier:
            for k in range(3):
                for j, l, v, h, u in trans[i, k]:
                    w = j, add(x, v)
                    if w not in nodes:
                        nodes[w] = len(nodes) + 1
                        hh.append(w)
        frontier = hh
    edges = []
    for (i, x), ii in nodes.items():
        for k in range(3):
            for j, l, v, h, u in trans[i, k][::2]:
                jj = nodes.get((j, add(x, v)))
                if jj:
                    yy = nodes.get((h, add(x, u)))
                    edges.append((ii, k, jj, l, (h, add(x, u)), yy))
    return nodes, edges


def solve(theta, depth, limit, budget, different=False):
    t0 = time.monotonic()
    nodes, edges = graph(theta, depth)
    cnt = len(nodes)
    adj = defaultdict(list)
    inc = defaultdict(list)
    solver = Solver(name="cd19")
    solver.add_clause([1])
    for q, (ii, k, jj, l, Y, yy) in enumerate(edges, cnt + 1):
        adj[ii, k].append(q)
        adj[jj, l].append(q)
        inc[Y].append(q)
        if yy:
            solver.add_clause([-yy, -q])

    def amo(arr):
        for a, b in combinations(arr, 2):
            solver.add_clause([-a, -b])

    for i in range(1, cnt + 1):
        for k in range(3):
            g = adj[i, k]
            solver.add_clause([-i] + g)
            for v in g:
                solver.add_clause([i, -v])
            amo(g)
    for g in inc.values():
        amo(g)
    if different == 2:
        # A mixed target receives at least one slot from each of its
        # adjacent layers. No solution can split off this node as a
        # monochrome K_3,3 or a double target with three parallel edges.
        for h in (0, 2):
            solver.add_clause([q for q, x in enumerate(edges, cnt + 1) if x[h] == 1])
    if different == 1:
        sons = [
            -q
            for q, e in enumerate(edges, cnt + 1)
            if 1 in (e[0], e[2])
            and list(nodes)[e[0] - 1][1] == list(nodes)[e[2] - 1][1]
        ]
        for q in sons:
            solver.add_clause([q])
    if limit:
        solver.append_formula(
            CardEnc.atmost(
                list(range(1, cnt + 1)),
                bound=limit,
                top_id=cnt + len(edges),
                encoding=EncType.seqcounter,
            )
        )
    solver.conf_budget(budget)
    val = solver.solve_limited()
    row = dict(
        theta=theta,
        d=depth,
        limit=limit,
        diff=different,
        n=cnt,
        e=len(edges),
        sat=val,
        secs=round(time.monotonic() - t0, 3),
    )
    if val:
        ids = set(solver.get_model())
        Z = [v for v, i in nodes.items() if i in ids]
        Y = [x[4] for q, x in enumerate(edges, cnt + 1) if q in ids]
        assert len(Y) * 2 == len(Z) * 3 and not set(Y) & set(Z)
        row.update(
            count=len(Z),
            Z=Z,
            Y=Y,
            choices=[
                (x[0], x[1], x[2], x[3])
                for q, x in enumerate(edges, cnt + 1)
                if q in ids
            ],
        )
    solver.delete()
    return row


if __name__ == "__main__":
    d, limit, bd, diff = map(int, sys.argv[1:5])
    for i in range(10, 180, 10):
        print(json.dumps(solve(i, d, limit, bd, diff)), flush=True)
