"""Interval transition experiments with exact difference logic.
Rows refer to the original table order of fivecol.py.
"""

from multiprocessing import Pool
from functools import lru_cache
import json, time, sys
from itertools import combinations
from onset import clauses
from seams import values, tables, D
from stripes import make_beta, basis, mul
import z3


@lru_cache(None)
def data(a):
    return list(tables(a))


def transfers(a, m, w, n, size):
    b = make_beta(n, tuple(w))
    u, err = values(n, tuple(w))
    # A cycle with <=size arcs has a translation part equal to the sum
    # of at most 2*size steps. The cubic norm bounds any nonzero sum below.
    M = max(sum(map(abs, mul(b, basis(j)))) for j in range(9))
    B = 16 * size * M
    assert B**2 * (2 * size * err + 2 * size) < D * D
    return (
        u + (tuple(-u[j - 1] for j in range(9)) if a == 110 else u[6:] + u[:6]) + (0,)
    )


def single(c):
    return z3.And(
        z3.Or(c), *[z3.Or(z3.Not(x), z3.Not(y)) for x, y in combinations(c, 2)]
    )


def trial(a, num, n, s, dep, timeout, shifts=None):
    w, m = data(a)[num]
    b = m[s:] + m[:s]
    ticks = time.monotonic()
    S = z3.SolverFor("QF_IDL")
    S.set(timeout=timeout)
    u = transfers(a, m, w, n, 105 * max(1, dep)) if shifts is None else shifts

    def check():
        return S.check()

    diff = [bool((m[j // 21] ^ b[j // 21]) >> (j % 21) & 1) for j in range(105)]
    status = []
    if dep <= 0:
        active = [z3.Bool("b%d" % i) for i in range(105)]
        for i in range(105):
            if diff[i]:
                S.add(active[i])
        for ix, sign in enumerate([1, -1]):
            P = [z3.Int("p%d_%d" % (ix, i)) for i in range(105)]
            for L in clauses(a, w, m if sign == 1 else b):
                ((i, y, h),) = [t for t in L if t[1]]
                C = []
                for j, z, k in L:
                    if z:
                        continue
                    delta = sign * (u[k] - u[h])
                    S.add(
                        z3.Implies(active[j], z3.And(active[i], P[j] - P[i] >= delta))
                    )
                    C.append(z3.And(active[j], P[j] - P[i] == delta))
                S.add(z3.Implies(active[i], single(C)))
            v = check()
            status.append(str(v))
            if v == z3.unsat or dep < 0:
                break
    else:
        full = [[] for _ in range(105)]
        for j, g in enumerate(diff):
            for k in range(dep - ((dep - int(g)) % 2)):
                y = True if g and k == 0 else z3.Bool("b%d_%d" % (j, (k - int(g)) // 2))
                t = z3.Int("p%d_%d" % (j, k))
                if k:
                    S.add(
                        z3.Implies(y, z3.And(full[j][k - 1][0], t > full[j][k - 1][1]))
                    )
                full[j].append((y, t))
        # Prune at first changes as well.
        for L in clauses(a, w, m):
            ((i, _, h),) = [v for v in L if v[1]]
            for j, yes, k in L:
                if yes:
                    continue
                if full[j]:
                    if not full[i]:
                        S.add(z3.Not(full[j][0][0]))
                    else:
                        S.add(
                            z3.Implies(
                                full[j][0][0],
                                z3.And(
                                    full[i][0][0],
                                    full[j][0][1] - full[i][0][1] >= u[k] - u[h],
                                ),
                            )
                        )
        for L in clauses(a, w, m):
            ev = [
                (y, t, yes ^ (k % 2), h, j)
                for j, yes, h in L
                for k, (y, t) in enumerate(full[j])
            ]
            for y, t, z, h, j in ev:
                S.add(
                    z3.Implies(
                        y,
                        single(
                            [
                                z3.And(Y, t - T == u[h] - u[H])
                                for Y, T, Z, H, J in ev
                                if z != Z and j != J
                            ]
                        ),
                    )
                )
        v = check()
        status.append(str(v))
    model = None
    if v == z3.sat and dep > 0:
        V = S.model()
        model = [
            [V.eval(t).as_long() for y, t in row if y is True or z3.is_true(V.eval(y))]
            for row in full
        ]
    return status, round(time.monotonic() - ticks, 4), model


def job(c):
    return list(c) + list(trial(*c))


if __name__ == "__main__":
    p, n, s, dep, ms, step = map(int, sys.argv[1:7])
    previous = set()
    idx = set()
    for src in sys.argv[7:]:
        if src.endswith(".jsonl"):
            for line in open(src):
                a, j, nn, shift, d, _, status, *_ = json.loads(line)
                assert n == nn and s == shift
                if "unsat" in status and (d <= 0 or d >= dep):
                    previous.add((a, j))
        else:
            idx.add(int(src))
    jobs = [
        (a, j, n, s, dep, ms)
        for a in (110, 240)
        for j in range(0, len(data(a)), step)
        if (not idx or j in idx) and (a, j) not in previous
    ]
    with Pool(p, maxtasksperchild=200) as pool:
        for rr in pool.imap_unordered(job, jobs):
            print(json.dumps(rr), flush=True)
