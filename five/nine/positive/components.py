"""Search for finite connected motifs mixing the two sources at a receiver.
Only the occupied sites of the block are required to be tiled. The root has
a specified three-bit source pattern, counted from the direct side.
"""

from collections import defaultdict, Counter
from itertools import combinations
from time import monotonic
from multiprocessing import Pool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
from blocks import graph, basis, add, zero
import sys, json


def target(angle, depth, weight, mask, budget, cap, tag=""):
    t = monotonic()
    V, E = graph(angle, depth)
    W = {i: v for v, i in V.items()}
    slot = defaultdict(list)
    ports = defaultdict(list)
    leaves = defaultdict(list)
    S = Solver(name="cd19")
    S.add_clause([1])

    def amo(L):
        for i, j in combinations(L, 2):
            S.add_clause([-i, -j])

    for e, (i, k, j, l, p, x) in enumerate(E, len(V) + 1):
        slot[i, k].append(e)
        slot[j, l].append(e)
        if i == 1 and not mask >> k & 1:
            S.add_clause([-e])
        if j == 1 and mask >> l & 1:
            S.add_clause([-e])
        ports[p].append(e)
        leaves[i].append(e)
        leaves[j].append(e)
        if x:
            S.add_clause([-e, -x])
        S.add_clause([-e, i])
        S.add_clause([-e, j])
    for i in W:
        for k in range(3):
            L = slot[i, k]
            S.add_clause([-i] + L)
            amo(L)
    for L in ports.values():
        amo(L)
    if weight:
        S.append_formula(
            CardEnc.atmost(
                list(W),
                bound=weight,
                top_id=len(V) + len(E),
                encoding=EncType.seqcounter,
            )
        )
    hist = Counter()
    path = f"motif{tag}-{angle}-{depth}-{weight}-{mask}.jsonl"
    n = 0
    status = "cap"
    with open(path, "w") as f:
        while n < cap:
            S.conf_budget(budget)
            ok = S.solve_limited()
            if ok is not True:
                status = "exhausted" if ok is False else "unknown"
                break
            A = set(v for v in S.get_model() if v > 0 and v <= len(V) + len(E))
            C = {1}
            nexts = [1]
            J = set()
            while nexts:
                i = nexts.pop()
                assert i in A
                for e in leaves[i]:
                    if e not in A:
                        continue
                    J.add(e)
                    a, _, b, _, p, x = E[e - len(V) - 1]
                    u = a + b - i
                    if u not in C:
                        C.add(u)
                        nexts.append(u)
            assert len(C) * 3 == 2 * len(J)
            Z = [W[i] for i in sorted(C)]
            rank = {i: j for j, i in enumerate(sorted(C))}
            B = []
            for e in sorted(J):
                i, k, j, l, p, x = E[e - len(V) - 1]
                B.append((rank[i], k, rank[j], l))
            Y = verify(angle, Z, B)
            M = tuple(sum(i == j for i, x in Z) for j in range(3))
            hist[M] += 1
            print(json.dumps([Z, B]), file=f)
            n += 1
            S.add_clause([-e for e in J])
    rec = [
        angle,
        depth,
        weight,
        mask,
        len(V),
        len(E),
        status,
        n,
        [(i, v) for i, v in hist.most_common(20)],
        S.accum_stats()["conflicts"],
        round(monotonic() - t, 3),
        path,
    ]
    S.delete()
    return rec


def verify(angle, Z, B):
    Z = [(i, tuple(v)) for i, v in Z]
    assert len(set(Z)) == len(Z)
    Y = []
    used = set()
    for a, k, b, l in B:
        i, x = Z[a]
        j, y = Z[b]
        assert j == (i - 1) % 3 and 0 <= k < 3 and 0 <= l < 3
        v = add(x, basis(i + 3 * k), -1)
        u = add(
            y, basis(j + 3 * l - (1 if angle == 110 else 3)), 1 if angle == 110 else -1
        )
        assert v == u
        used.update([(a, k), (b, l)])
        Y.append(((i + 1) % 3, v))
    assert len(used) == 3 * len(Z) == 2 * len(B)
    assert len(Y) == len(set(Y)) and not set(Y) & set(Z)
    return Y


def test(x):
    return target(*x)


if __name__ == "__main__":
    p, depth, limit, cap = map(int, sys.argv[1:5])
    tag = sys.argv[5]
    with Pool(p, maxtasksperchild=2) as pool:
        for x in pool.imap_unordered(
            test,
            [
                (a, depth, int(w), mask, limit, cap, tag)
                for w in sys.argv[6:]
                for a in [110, 240]
                for mask in [1, 6]
            ],
        ):
            print(json.dumps(x), flush=True)
