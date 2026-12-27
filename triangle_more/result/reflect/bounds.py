"""Bounds on d and on the number of missing roots. Python 3.10+, python-flint.
Run from the directory containing this module.
"""

from functools import lru_cache
from math import gcd, lcm, isqrt
from pathlib import Path
from collections import defaultdict
import argparse
import subprocess
from flint import fmpz_poly as Z, nmod_poly as P
from quotient import possibilities

if not __debug__:
    raise RuntimeError("Keep assertions")

LIMIT = 50000


@lru_cache(None)
def divisors(m):
    return sorted(
        {v for t in range(1, isqrt(m) + 1) if m % t == 0 for v in (t, m // t)}
    )


@lru_cache(None)
def phi(m):
    return sum(gcd(i, m) == 1 for i in range(m))


@lru_cache(None)
def orbit(m):
    assert m > 1 and gcd(m, 7) == 1
    H = set()
    x = 1
    while x not in H:
        H.add(x)
        H.add(-x % m)
        x = 7 * x % m
    return H


def floor_root(x, n):
    # Return floor(x^(1/n)) using only integer arithmetic.
    if n == 1:
        return x
    if n == 2:
        return isqrt(x)
    if n == 4:
        return isqrt(isqrt(x))
    assert n == 3
    lo = 0
    hi = 1 << ((x.bit_length() + 2) // 3)
    while hi - lo > 1:
        t = (hi + lo) // 2
        if t**n <= x:
            lo = t
        else:
            hi = t
    return lo


@lru_cache(None)
def rough_eta(e):
    if e <= 5:
        return 0
    H = orbit(e)
    cap = min(phi(e) // 2, floor_root(16 * e**3 // 5, 4))
    if len(H) > cap or 3 in H or 5 in H:
        return 0
    for a in H:
        if a == 1:
            continue
        if all((1 + j * (a - 1)) % e in H for j in (-2, -1, 2)):
            return 0
    return cap


def allowed_orders(d, q):
    for L in divisors(2 * d):
        f = L // gcd(q, L)
        yield L, (f, 2 * f) if f % 2 else (f, f // 2) if f % 4 == 2 else (f,)


def eta_limit(d, q, eta):
    total = 0
    for L, E in allowed_orders(d, q):
        total += max(phi(L) * eta(e) // phi(e) for e in E)
    return total


@lru_cache(None)
def rough_limit(d, q):
    return eta_limit(d, q, rough_eta)


@lru_cache(None)
def exceptions(n, K, R):
    good = []
    for L, V in possibilities()[n].items():
        if L > 2 and L % 7 and min(lcm(7**R, p) for p in V) < K * K:
            good.append((L, tuple(j for j in range(1, (L + 1) // 2) if gcd(j, L) == 1)))
    return good


def feasible(d, n, a, b, K, R, s):
    # Return a lower bound on r, or None for an impossible branch.
    if s < R:
        return None
    f = a + b - 2
    r = max(0, d - (s - int(R == 2)) // R)
    miss = d - r
    if (1 + a * (a - 1) + b * (b - 1)) * miss < d:
        return None
    lhs = d * a * b * r**f
    rhs = (4 * d) ** f
    if lhs > rhs:
        cap = 1
        for L, J in exceptions(n, K, R):
            if d % L == 0:
                cap += 2 * sum(2 * j * d < L * r for j in J)
        if lhs > rhs * cap:
            return None
    return r


def preliminary():
    rows = []
    for n in (4, 5, 6):
        for a in range(1, n + 1):
            for b in range(1, 8 - n):
                if a + b < 4:
                    continue
                K = (n + 1 - a) ** 2 + (8 - n - b) ** 2 + a + b - 2
                t = min(4, a + b - 2)
                for R in (1, 2):
                    if 7**R >= K * K:
                        continue
                    qs = [1] + [
                        q
                        for q, V in possibilities()[0].items()
                        if q % 7 and min(lcm(7**R, p) for p in V) < K * K
                    ]
                    for d in range(2, LIMIT):
                        if gcd(d, 21) != 1:
                            continue
                        for q in qs:
                            if (2 * d) % q or 2 * d == q:
                                continue
                            if q % 2 == 0 and d % 2 and (7**R) * 27 >= K * K:
                                continue
                            s = min(
                                2 * d,
                                floor_root((4 * d) ** t * q // (2 * d * (t + 1)), t),
                            )
                            if feasible(d, n, a, b, K, R, s) is None:
                                continue
                            s = min(s, rough_limit(d, q))
                            if feasible(d, n, a, b, K, R, s) is None:
                                continue
                            rows.append((d, n, a, b, K, R, q, s))
    return rows


def needed(rows):
    return sorted(
        {
            e
            for d, n, a, b, K, R, q, s in rows
            for L, E in allowed_orders(d, q)
            for e in E
            if rough_eta(e) > 0
        }
    )


def order_seven(e):
    x = 7 % e
    j = 1
    while x != 1:
        x = 7 * x % e
        j += 1
        assert j < e
    return j


def factor_data(orders, filename):
    data = {
        int(j): f
        for j, f in (s.split() for s in Path(filename).read_text().splitlines())
    }
    text = []
    for e in orders:
        f = data[e]
        assert (
            set(f) <= set("0123456") and f[-1] == "1" and len(f) == order_seven(e) + 1
        )
        p = P(list(map(int, f)), 7)
        assert P(list(map(int, Z.cyclotomic(e))), 7) % p == 0
        text.append(f"{e} {f}\n")
    return "".join(text)


def run_eta(orders, exe):
    inp = factor_data(orders, "factors.txt")
    r = subprocess.run([exe], input=inp, text=True, capture_output=True, check=True)
    return r.stdout


def read_eta(orders, text):
    data = [tuple(map(int, s.split())) for s in text.splitlines()]
    assert [e for e, h in data] == orders
    values = dict(data)

    def eta(e):
        if not rough_eta(e):
            return 0
        return min(rough_eta(e), values[e])

    return eta


def finish(rows, eta):
    out = defaultdict(list)
    for d, n, a, b, K, R, q, s in rows:
        s = min(s, eta_limit(d, q, eta))
        r = feasible(d, n, a, b, K, R, s)
        if r is None:
            continue
        miss = d - r
        # e=-1 is always missed when d is even. If q is even,
        # both primitive fourth roots are missed when 4 divides d.
        required = int(d % 2 == 0) + 2 * int(q % 2 == 0 and d % 4 == 0)
        if miss < required:
            continue
        other = [
            len(orbit(x)) for x in divisors(d) if x > 2 and not (x == 4 and q % 2 == 0)
        ]
        if not other or miss - required < min(other):
            r = d - required
            if (1 + a * (a - 1) + b * (b - 1)) * required < d:
                continue
        out[d].append((n, a, b, R, q, r))
    return dict(sorted(out.items()))


def thresholds(out):
    return {
        d: [min([r for m, a, b, R, q, r in L if m == n] + [d + 1]) for n in (4, 5, 6)]
        for d, L in out.items()
    }


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--exe", help="Run the compiled penta.cpp and compare with eta.txt")
    ap.add_argument("--write", help="Write the table used by final.py")
    args = ap.parse_args()
    rows = preliminary()
    orders = needed(rows)
    print(
        "Branches, max d, orders, max order",
        len(rows),
        max(v[0] for v in rows),
        len(orders),
        max(orders),
        flush=True,
    )
    text = Path("eta.txt").read_text()
    if args.exe:
        assert run_eta(orders, args.exe) == text
    out = finish(rows, read_eta(orders, text))
    table = "".join(
        " ".join(map(str, [d] + v)) + "\n" for d, v in thresholds(out).items()
    )
    print("Remaining", len(out), list(out))
    print(
        "Possible R=2",
        [d for d, L in out.items() if any(R == 2 for n, a, b, R, q, r in L)],
    )
    if args.write:
        Path(args.write).write_text(table)
