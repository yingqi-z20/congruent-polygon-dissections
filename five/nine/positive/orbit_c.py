"""Family III C with o=0. Search for locally consistent choices at arbitrary
edge/vertex probes, with exact cyclotomic point identifications. Containment
is tested in floating point; outcomes guide subsequent work only.
"""

from cmath import exp
from math import pi, cos, gcd, sin
from functools import cache
from itertools import combinations
from time import monotonic
from random import Random
from multiprocessing import Pool
import sys, json
from pysat.solvers import Solver
from flint import fmpz_poly


@cache
def basis(m):
    f = fmpz_poly.cyclotomic(m)
    x = fmpz_poly([0, 1])
    p = fmpz_poly([1])
    out = []
    for _ in range(m):
        out.append(tuple(int(j) for j in p.coeffs()))
        p = (p * x) % f
    assert p == 1
    return out


def run(spec, trial, limit, cap, depth):
    m, k, H, L, N = spec
    # h=H/N, ic=L(q-conj(q))/N
    # W1=wF, W2=w^2F, R=SF, Y-qF and D+qSF
    tick = monotonic()
    z = exp(2j * pi / m)
    q = z**k
    h = H / N
    c = 2 * L * sin(2 * pi * k / m) / N
    T = 1j * c * (1 + q)
    Y, D = T - q * h, T + q * h
    r = z ** (m // 9)
    w = m // 3
    rng = Random(89897 * trial + m**2 * 61 + k + H * 507 + L * 73)
    if trial < 9:
        root = r**trial * (1 - 1.3e-7 + 0.7e-7j)
    elif trial < 18:
        root = r ** (trial - 9) * (1 + r) / 2 * (1 - 1.19e-7 + 0.59e-7j)
    elif trial % 2:
        root = (
            (1 + (r - 1) * rng.random())
            * r ** rng.randrange(9)
            * (1 - rng.random() ** 4)
        )
    else:
        root = exp(2j * pi * rng.random()) * rng.random()

    def check(v):
        return abs(v) < 1.00000001 and max((a * v).real for a in normals) < bound

    normals = [-(r**j) for j in range(9)]
    bound = cos(pi / 9)
    U = basis(m)
    high = max(abs(x) for a in U for x in a)
    base = 4 * (depth + 4) * (abs(H) + 4 * abs(L)) * high + 1
    B = [sum(x * base**i for i, x in enumerate(a)) for a in U]
    # shifts in units of 1/N, tuple (angle,reversed,translation before both)
    shifts = {}
    for sig in (-1, 1):
        for j in range(m):
            for s in (0, 1):
                t = 1 - 2 * s

                def b(a):
                    return B[(t * (a - j)) % m]

                v = L * (b(k) - b(-k) + b(2 * k) - b(0)) + sig * H * b(k)
                shifts[j, s, sig] = v

    def turn(p, t):
        j, s, u = p
        return ((j + t) % m, s, u)

    def conj(p):
        j, s, u = p
        return ((-j) % m, 1 - s, u)

    def add(p, sig, sign):
        j, s, u = p
        return (j, s, u + sign * shifts[j, s, sig])

    def forward(p):
        a = turn(p, k + m // 2)
        b = turn(conj(p), k)
        return add(a, -1, 1), add(b, 1, 1)

    def inv(p):
        return turn(add(p, -1, -1), m // 2 - k), conj(turn(add(p, 1, -1), -k))

    start = (0, 0, 0)
    VV = {}
    S = Solver(name="cd19")
    loc = {}

    def one(L):
        S.add_clause(L)
        for a, b in combinations(L, 2):
            S.add_clause([-a, -b])

    def canon(p):
        j, s, u = p
        return ((-j if s else j) % w, 0, u)

    Q = [(start, root)]
    done = {start}

    def fill(p, x):
        for i in range(3):
            a = turn(p, i * w)
            y = x * z ** (i * w)
            for t, v in [(a, y), (conj(a), y.conjugate())]:
                loc.setdefault(t, v)
                assert abs(loc[t] - v) < 1e-7

    def index(t, v):
        if t in VV:
            return VV[t]
        if not check(v) or not check(Y - q * v) or not check(D + q * v.conjugate()):
            VV[t] = 0
            return 0
        idx = len(VV) + 1
        VV[t] = idx
        return idx

    def queue(p, x):
        t = canon(p)
        if t not in done:
            done.add(t)
            j, s, u = p
            val = x.conjugate() if s else x
            todo.append((t, val * z ** ((t[0] + (j if s else -j)) % m)))

    try:
        for level in range(depth + 1):
            todo = []
            for p, x in Q:
                fill(p, x)
                for i in range(3):
                    j = turn(p, i * w)
                    for t in [j, conj(j)]:
                        v = loc[t]
                        F = [turn(t, w), turn(t, -w), conj(t)]
                        candidates = [index(a, loc[a]) for a in F]
                        for f, g in zip(
                            inv(t), [(Y - v) / q, ((v - D) / q).conjugate()]
                        ):
                            a = index(f, g)
                            if a:
                                candidates.append(a)
                                queue(f, g)
                        one([a for a in candidates if a])
                        if index(t, v):
                            for u, g in zip(
                                forward(t), [Y - q * v, D + q * v.conjugate()]
                            ):
                                queue(u, g)
                if len(VV) >= cap:
                    break
            S.conf_budget(limit)
            val = S.solve_limited()
            if val is not True or len(VV) >= cap or not todo:
                break
            Q = todo
        return [
            spec,
            trial,
            level,
            len(VV),
            len(done),
            val,
            S.accum_stats()["conflicts"],
            round(monotonic() - tick, 4),
        ]
    finally:
        S.delete()


def choices(orders, bounds):
    for m in orders:
        assert m % 18 == 0
        for k in range(1, m // 2):
            if gcd(k, m // 6) != 1:
                continue
            for n in bounds:
                for a, b in [
                    (1, 1),
                    (2, 1),
                    (4, 1),
                    (8, 1),
                    (1, 2),
                    (3, 1),
                    (6, 1),
                    (5, 2),
                    (1, 3),
                    (1, 4),
                ]:
                    for h in (-a, a):
                        for l in (-b, b):
                            c = 2 * l * sin(2 * pi * k / m) / n
                            if abs(h) / n > 0.89 or abs(c) > 0.48:
                                continue
                            if abs(c * (1 + exp(2j * pi * k / m))) > 0.8:
                                continue
                            yield m, k, h, l, n


def test(args):
    p, limit, cap, dep, trials = args
    tested = []
    for j in trials:
        row = run(p, j, limit, cap, dep)
        tested.append(row)
        if row[5] is False:
            break
    return tested


if __name__ == "__main__":
    workers, limit, cap, depth, count, num = map(int, sys.argv[1:7])
    if sys.argv[7].endswith(".jsonl"):
        params = [
            tuple(a[0][0])
            for a in map(json.loads, open(sys.argv[7]))
            if a[-1][5] is not False
        ]
    else:
        params = list(
            dict.fromkeys(
                choices([int(s) for s in sys.argv[7:]], [10, 16, 25, 60, 120])
            )
        )
        Random(919).shuffle(params)
    if num > 0:
        params = params[:num]
    t = [0, 1, 9, 10, 2, 11, 3, 4, 5, 12, 13, 6, 7, 8, 14, 15, 16, 17] + list(
        range(18, count)
    )
    with Pool(workers, maxtasksperchild=25) as w:
        for out in w.imap_unordered(
            test, [(p, limit, cap, depth, t[:count]) for p in params]
        ):
            print(json.dumps(out), flush=True)
