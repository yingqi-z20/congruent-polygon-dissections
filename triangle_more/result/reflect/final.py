"""Exact finite screening for even m not divisible by 3. Requires python-flint."""

import argparse
import itertools
import math
import subprocess
from pathlib import Path
from collections import Counter
from flint import nmod_poly as P, fmpq_poly as Q, fmpz_poly as Z

if not __debug__:
    raise RuntimeError("Keep assertions")


def factor_data(m):
    M = P([-1] + [0] * (m - 1) + [1], 7)
    factors = M.factor()[1]
    f = P([1], 7)
    data = []
    y = P([0, 1], 7)
    for p, e in sorted(factors, key=lambda z: tuple(map(int, z[0]))):
        f *= p**e
        for k in range(1, e + 1):
            # Linear map from F_7[Y]/(p^k) to eight coordinates over F_7.
            # Arbitrary collisions only increase the list handed back to Python.
            q = p**k
            n = q.degree()
            forms = [
                [
                    int(i == j)
                    if n <= 8
                    else pow(17 * n + 3 * i + 10 * j + 37 * i * j, 5 + i, 101) % 7
                    for j in range(n)
                ]
                for i in range(8)
            ]
            values = []
            v = P([1], 7)
            for _ in range(m):
                u = list(map(int, v))
                h = [sum(x * a for x, a in zip(u, row)) % 7 for row in forms]
                values.append(sum(x << (8 * i) for i, x in enumerate(h)))
                v = v * y % q
            data.append([p.degree()] + values)
    assert f == M
    return M, sorted(data, reverse=True)


def rot(t, m):
    return {tuple(sorted((a - b) % m for a in t)) for b in t}


def delta(t, m):
    w = Counter((a - b) % m for a in t for b in t)
    return [w[i] for i in range(m)]


def canon(t, u, m):
    return min(
        (tuple(sorted(x * k % m for x in t)), tuple(sorted(x * k % m for x in u)))
        for k in range(m)
        if math.gcd(k, m) == 1
    )


def normalize_pass(m, t, u, F, D):
    g = Q([-1] + [0] * (m - 1) + [1])
    h = Q([-1] + [0] * (m // 2 - 1) + [1])
    I = Q(F).xgcd(g)[1]
    assert Q(F) * I % g == Q([1])
    for a, b in itertools.product(rot(t, m), rot(u, m)):
        C = Q([a.count(i) - b.count(-i % m) for i in range(m)])
        U = C * I % g
        den = int(U.denom())
        assert den % 7 == 0
        if D % (den ** (m // 2)):
            continue
        W = int((U * h % g).denom())
        if D % (W ** (3 * m // 2)):
            continue
        yield canon(a, b, m)


def lift(d, pairs):
    assert d in (4, 8, 16)
    m = 2 * d
    f = Z([-1] + [0] * (m - 1) + [1])
    profiles = set()
    for a, b in pairs:
        v = a[1:] + b[1:]
        for bits in itertools.product((0, 1), repeat=5):
            t = [x + d * y for x, y in zip(v, bits)]
            if math.gcd(m, *t) > 1:
                continue
            T = (0, *t[: len(a) - 1])
            U = (0, *t[len(a) - 1 :])
            F = [x - y for x, y in zip(delta(T, m), delta(U, m))]
            D = f.resultant(Z(F))
            if not D or D % (7**d):
                continue
            for pair in normalize_pass(m, T, U, F, D):
                assert m == 8 and D == -(7**5), (m, pair, D)
                profiles.add(pair)
    return profiles


def run(d, req, exe):
    M, data = factor_data(d)
    inp = "\n".join(" ".join(map(str, v)) for v in [[d, len(data)] + req] + data)
    result = subprocess.run(
        [exe], input=inp, text=True, capture_output=True, check=True
    )
    exact = nonsingular = 0
    pairs = set()
    for row in result.stdout.splitlines():
        n, *v = map(int, row.split())
        assert n in (4, 5, 6) and len(v) == 7
        t, u = v[:n], v[n:]
        assert t[0] == u[0] == 0 and math.gcd(d, *v) == 1
        F = [x - y for x, y in zip(delta(t, d), delta(u, d))]
        if M.gcd(P(F, 7)).degree() < req[n - 4]:
            continue
        exact += 1
        f = Z([-1] + [0] * (d - 1) + [1])
        D = f.resultant(Z(F))
        if not D:
            continue
        nonsingular += 1
        I = Q(F).xgcd(Q(f))[1]
        assert Q(F) * I % Q(f) == Q([1])
        for pair in itertools.product(rot(t, d), rot(u, d)):
            h, g = pair
            C = Q([h.count(i) - g.count(-i % d) for i in range(d)])
            U = C * I % Q(f)
            K = sum(count**2 for s in pair for count in Counter(s).values())
            if U.denom() < K * K:
                pairs.add(pair)
    profiles = lift(d, pairs) if pairs else set()
    if d == 4:
        assert profiles == {((0, 0, 1, 1), (0, 2, 3)), ((0, 1, 1, 4), (0, 3, 6))}
    else:
        assert not profiles
    print(
        d,
        exact,
        nonsingular,
        len(pairs),
        len(profiles),
        result.stderr.strip(),
        flush=True,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("exe")
    p.add_argument("--lo", type=int, default=2)
    p.add_argument("--hi", type=int, default=49999)
    args = p.parse_args()
    print("d exact nonsingular small-denominator lifted : [n hashes hits]...")
    for row in Path("table.txt").read_text().splitlines():
        d, *req = map(int, row.split())
        if args.lo <= d <= args.hi:
            run(d, req, args.exe)
