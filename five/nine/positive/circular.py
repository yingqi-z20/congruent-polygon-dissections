"""Search for exactly periodic interior stripes. Only coordinates on one
20-degree sector are used, and boundary contacts are not imposed.
The circle computations use floating breakpoints and need exact replay
before any successful candidate can be used in a proof.
"""

import cmath
from math import floor, gcd
from bisect import bisect_right
from itertools import product, combinations
from multiprocessing import Pool
from time import monotonic
import json, sys
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

r = cmath.exp(2j * cmath.pi / 9)
w = r**3


def cols(D):
    Q = sorted(
        [
            (x, y)
            for x in range(-2 * D, 2 * D + 1)
            for y in range(-2 * D, 2 * D + 1)
            if 0 < x * x - x * y + y * y <= D * D
        ],
        key=lambda h: h[0] ** 2 - h[0] * h[1] + h[1] ** 2,
    )
    for x, y in Q:
        if x <= 0 or y < 0 or y > x:
            continue
        a = x + y * w
        for z, v in Q:
            b = z + v * w
            # b.conj c + w^2 a c.conj = -a.conj b
            e = b.real**2 + b.imag**2 - abs(a) ** 2
            if abs(e) < 1.0e-7:
                continue
            h = -a.conjugate() * b
            c = (b * h - w * w * a * h.conjugate()) / e
            if abs(c) > D + 0.00001:
                continue
            n = round(c.imag / w.imag)
            m = round(c.real + 0.5 * n)
            if abs(c - m - n * w) > 1.0e-7:
                continue
            R = 1j * (r * b - a).conjugate()
            R /= (a * R).real
            assert (
                abs((R * r * r * c).real - 1) < 1.0e-7
                and abs((R * r * b).real - 1) < 1.0e-7
            )
            yield ((x, y), (z, v), (m, n)), R


def separate(seq):
    A = [0.0]
    for x in sorted(h % 1 for h in seq):
        if x > 1 - 1.0e-7:
            break
        if x - A[-1] > 1.0e-7:
            A.append(x)
    return A


def constraints(a, b, depth):
    # Breakpoints on a source pulled from one target, then from other sources.
    D = [0.0]
    for j in range(depth):
        D = separate(
            [
                *D,
                *[-x for x in a + b],
                *[p + s * (x - y) for p in D for s in (1, -1) for x, y in zip(a, b)],
            ]
        )
    T = [separate([x + o for o in (u, v) for x in D]) for u, v in zip(a, b)]

    def pull(sh):
        cuts = separate(t - x for g, x in zip(T, sh) for t in g) + [1.0]
        for l, h in zip(cuts, cuts[1:]):
            row = []
            for j, x in enumerate(sh):
                t = (l + h) * 0.5 + x
                row.append((floor(t), bisect_right(T[j], t % 1) - 1))
            yield tuple(row)

    return T, [list(dict.fromkeys(pull(sh))) for sh in (a, b)]


def test(case):
    a, K, M, n, depth, extra, limit = case
    tic = monotonic()
    D = [x + y * w for x, y in K]
    R = 1j * (r * D[1] - D[0]).conjugate()
    R *= M / (D[0] * R).real
    if a == 110:
        R /= 1 + 1 / r
    Y = [(R * r**i).real for i in range(9)]
    L = [-Y[i - 1] for i in range(9)] if a == 110 else Y[6:] + Y[:6]
    S = Solver(name="cd19")
    idx = {}

    def lit(*key):
        return idx.setdefault(key, len(idx) + 1)

    def Z(i, h):
        return 1 + (i % 3) * n + (h % n)

    def exactly(arr):
        S.add_clause(arr)
        for x, y in combinations(arr, 2):
            S.add_clause([-x, -y])

    def E(i, j, h, k, b):
        return 3 * n + lit(i, j, h % n, k, b)

    try:
        S.add_clause([1])
        S.add_clause([-n])
        details = []
        for i in range(3):
            T, P = constraints(Y[i::3], L[i::3], depth)
            details.append([list(map(len, T)), list(map(len, P))])
            for h in range(n):
                for j in range(3):
                    for k in range(len(T[j])):
                        exactly([-Z(i, h), E(i, j, h, k, 0), E(i, j, h, k, 1)])
                for typ, rows in enumerate(P):
                    for row in rows:
                        exactly(
                            [Z(i + 1 - 2 * typ, h)]
                            + [E(i, j, h + y, k, typ) for j, (y, k) in enumerate(row)]
                        )
        top = 3 * n + len(idx)
        if extra:
            for i in range(3):
                f = CardEnc.equals(
                    [Z(i, h) for h in range(n)],
                    bound=n * 2 // 5,
                    top_id=top,
                    encoding=EncType.seqcounter,
                )
                S.append_formula(f)
                top = f.nv
        S.conf_budget(limit)
        ok = S.solve_limited()
        note = [
            *case,
            top,
            ok,
            S.accum_stats()["conflicts"],
            round(monotonic() - tic, 4),
        ]
        if ok:
            model = set(S.get_model())
            note.append([[int(Z(i, h) in model) for h in range(n)] for i in range(3)])
            note.append(details)
            note.append([key for key, j in idx.items() if 3 * n + j in model])
        return note
    finally:
        S.delete()


def tasks(D, N, d, maxm, L):
    seen = set()
    for K, R in cols(D):
        if gcd(*(x for z in K for x in z)) > 1:
            continue
        if K in seen:
            continue
        seen.add(K)
        for a in (240, 110):
            for m, n in product(range(1, maxm + 1), range(5, N + 1, 5)):
                if gcd(m, n // 5) > 1:
                    continue
                yield a, K, m, n, d, n < 20, L


if __name__ == "__main__":
    p, *args = map(int, sys.argv[1:])
    with Pool(p, maxtasksperchild=20) as pool:
        for z in pool.imap_unordered(test, list(tasks(*args)), chunksize=5):
            print(json.dumps(z), flush=True)
