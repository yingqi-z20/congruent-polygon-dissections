#!/usr/bin/env python3
"""Exact verification for the twelve-motion square construction.

Only the standard library is needed for verification. The optional --build
command constructs new certificates using python-sat. A certificate records
only new triangles. Removed triangles are inferred from the affected points.
"""
from __future__ import annotations

import argparse
from functools import cmp_to_key, cache
from itertools import combinations, product
from pathlib import Path

Pair = tuple[int, int]
Tile = tuple[int, int, int]
ORIGIN = (0, 0)
A = (1, 0)
B = (0, 1)
D = ((A, B), (A, (1, -1)), ((0, 1), (-1, 1)))
RADIUS = 7
COPIES = (0, 4, 8)
CERT = Path(__file__).with_name("square_patches.txt")
# Each pair (a,b) denotes a + b theta, theta = (sqrt(5)-1)/2.
# 0 denotes a translation of {0,1,theta}, 1 its reversed translate.
TABLE = (
    ((0, 0), (1, -1), 1), ((2, -2), (1, 0), 0),
    ((1, 1), (3, -2), 0), ((2, 0), (1, 2), 1),
    ((4, -2), (3, 0), 0), ((2, 2), (4, -1), 1),
    ((4, 0), (3, 2), 1), ((4, 1), (5, 0), 0),
)
STENCILS = ((ORIGIN, A, B), (ORIGIN, A, (1, -1)))


def require(test, msg):
    if not test:
        raise AssertionError(msg)


def plus(x: Pair, y: Pair) -> Pair:
    return x[0]+y[0], x[1]+y[1]


def minus(x: Pair, y: Pair) -> Pair:
    return x[0]-y[0], x[1]-y[1]


def times(n: int, x: Pair) -> Pair:
    return n*x[0], n*x[1]


@cache
def sign(x: Pair) -> int:
    """Sign of (2a-b)+b sqrt(5) by comparing integer squares."""
    a, b = x
    p = 2*a-b
    if p >= 0 and b >= 0:
        return int(p+b > 0)
    if p <= 0 and b <= 0:
        return -1
    return 1 if (p > 0) == (p*p > 5*b*b) else -1


def compare(x, y):
    return sign(minus(x, y))


def mod(x: Pair, m: int) -> Pair:
    a, b = x
    a %= m
    while sign((a, b)) < 0:
        a += m
    while sign((a-m, b)) >= 0:
        a -= m
    return a, b


@cache
def mode(center2: Pair) -> int:
    """The argument is twice the center coordinate."""
    v = mod(center2, 12)
    for p, q, t in TABLE:
        require(v not in (times(2, p), times(2, q)), ("endpoint", v))
        if compare(times(2, p), v) < 0 < compare(times(2, q), v):
            return t
    return -1


def check_table():
    intervals = []
    for p, q, t in TABLE:
        require(compare(p, q) < 0, (p, q))
        for h in STENCILS[t]:
            intervals.append((plus(p, h), plus(q, h)))
    intervals.sort(key=cmp_to_key(lambda p, q: compare(p[0], q[0])))
    left = ORIGIN
    for p, q in intervals:
        require(p == left, (p, left))
        left = q
    require(left == (6, 0), left)
    return len(intervals)


def atoms():
    cuts = {mod((a, b), 6) for a in range(6) for b in range(-12, 13)}
    values = sorted(cuts, key=cmp_to_key(compare)) + [(6, 0)]
    require(values[0] == ORIGIN and len(values) == 151, values)
    return list(zip(values, values[1:]))


def points(tile: Tile):
    a, b, t = tile
    return tuple((a+i, b+j) for i, j in STENCILS[t])


def holes(kind):
    small = [ORIGIN]
    if kind:
        a, b = D[kind-1]
        small.extend((a, b, plus(a, b)))
    h = {(a+i, b) for a, b in small for i in COPIES}
    require(len(h) == len(small)*3, h)
    return h


def instance(kind: int, interval):
    """Return the deletion set and the entire old patch, including its rim."""
    h = holes(kind)
    x0 = min(x for x, _ in h)-RADIUS
    x1 = max(x for x, _ in h)+RADIUS
    j0 = min(j for _, j in h)-RADIUS
    j1 = max(j for _, j in h)+RADIUS
    old, region = set(), set()
    center2 = plus(*interval)
    for x, j in product(range(x0-1, x1+1), range(j0-1, j1+2)):
        # All possible boundaries are in atoms(): b0 in [-2,2] and |j|<=9.
        require(abs(j) <= 9, j)
        t = mode(plus(center2, (2*x, 2*j)))
        if t < 0:
            continue
        tile = x, j, t
        p = points(tile)
        if any(x0 <= a <= x1 and j0 <= b <= j1 for a, b in p):
            require(region.isdisjoint(p), tile)
            region.update(p)
            old.add(tile)
    require(all((x, j) in region for x in range(x0, x1+1)
                for j in range(j0, j1+1)), "incomplete reference")
    require(all(-8 <= x <= 18 and -9 <= j <= 9 for x, j in region),
            "support bound")
    return h, old, region


def build_one(h, old, region):
    from pysat.solvers import Solver

    allowed = region-h
    incident = {p: [] for p in allowed}
    choices = []
    for a, b in sorted(allowed):
        for t in range(2):
            tile = a, b, t
            if all(q in allowed for q in points(tile)):
                choices.append(tile)
                for q in points(tile):
                    incident[q].append(len(choices))
    with Solver(name="g4") as sat:
        for v in incident.values():
            sat.add_clause(v)
            for a, b in combinations(v, 2):
                sat.add_clause([-a, -b])
        sat.set_phases([i if e in old else -i
                        for i, e in enumerate(choices, 1)])
        require(sat.solve(), "no patch")
        # Prefer keeping the old tiling away from the holes. Correctness never
        # depends on optimality or on the SAT implementation.
        preferred = [(min(abs(e[0]-a)+abs(e[1]-b) for a, b in h), i)
                     for i, e in enumerate(choices, 1) if e in old]
        occupied = set(sat.get_model())
        for _, i in sorted(preferred, reverse=True):
            if i in occupied:
                sat.add_clause([i])
            elif sat.solve(assumptions=[i]):
                sat.add_clause([i])
                require(sat.solve(), "lost solution")
                occupied = set(sat.get_model())
        require(sat.solve(), "greedy preference failed")
        chosen = {choices[i-1] for i in sat.get_model() if i > 0}
    return chosen-old


def check_one(h, old, region, new):
    seen = set(h)
    require(old.isdisjoint(new), "new tile already in background")
    for a, b, t in sorted(new):
        require(t in (0, 1), ("bad tile", a, b, t))
        for p in points((a, b, t)):
            require(p in region and p not in seen, ("collision", p))
            seen.add(p)
    for tile in old:
        p = points(tile)
        if seen.isdisjoint(p):
            seen.update(p)
        else:
            require(set(p) <= seen, ("partial old tile", tile))
    require(seen == region, "not a partition")


def encode(tile):
    a, b, t = tile
    return (a+8)*38 + (b+9)*2+t


def decode(n):
    require(0 <= n < 27*38, n)
    return n//38-8, n%38//2-9, n%2


def build():
    lines = []
    for kind in range(3):
        for s, pair in enumerate(atoms()):
            h, old, region = instance(kind, pair)
            new = build_one(h, old, region)
            check_one(h, old, region, new)
            values = [kind, s] + sorted(map(encode, new))
            lines.append(" ".join(map(str, values)))
    CERT.write_text("\n".join(lines)+"\n", encoding="ascii")


def check_patches():
    all_rows = {}
    for row in CERT.read_text(encoding="ascii").splitlines():
        kind, s, *tiles = map(int, row.split())
        require((kind, s) not in all_rows and len(set(tiles)) == len(tiles),
                ("duplicate", kind, s))
        all_rows[kind, s] = {decode(t) for t in tiles}
    n = size = 0
    for kind in range(3):
        for s, pair in enumerate(atoms()):
            data = instance(kind, pair)
            changes = all_rows.pop((kind, s))
            check_one(*data, changes)
            n += 1
            size += len(changes)
    require(not all_rows, "extra certificate")
    return n, size


def neg(d):
    return tuple(times(-1, x) for x in d)


def projected_rays():
    turns = (D[0], D[1], neg(D[2]), neg(D[0]), neg(D[1]), D[2])
    nominal = {frozenset(STENCILS[0])}

    def add(points, expected, x, sequence):
        for index in sequence:
            a, b = turns[index]
            u, v, z = plus(x, a), plus(x, b), plus(x, plus(a, b))
            require(points.isdisjoint((u, v, z)), ("collision", x, index))
            points.update((x, u, v, z))
            expected.update((frozenset((x, u, v)), frozenset((z, u, v))))
            x = z
        return x

    def extras(points, expected):
        possible = {frozenset((x, plus(x, a), plus(x, b)))
                    for x in points for a, b in (D[0], neg(D[0]))
                    if plus(x, a) in points and plus(x, b) in points}
        require(expected <= possible, "bad projected diamond")
        return possible-expected

    for s in range(6):
        p, q = {ORIGIN}, set()
        v = add(p, q, ORIGIN, [s]*4)
        add(p, q, v, [s]*4)
        require(not extras(p, q), "straight wire")
        for j in (-1, 1):
            p, q = {ORIGIN}, set()
            v = add(p, q, ORIGIN, [s]*4)
            add(p, q, v, [(s+j) % 6]*4)
            x = extras(p, q)
            require(len(x) == 1 and all(v in t for t in x), "angle")
    for kind in ("variable", "equation"):
        p = set(STENCILS[0]) if kind == "variable" else {ORIGIN}
        q = nominal.copy() if kind == "variable" else set()
        for x, i in zip(STENCILS[0], (3, 1, 5)):
            add(p, q, x if kind == "variable" else ORIGIN, [i]*4)
        ext = extras(p, q)
        require(len(ext) == (0 if kind == "variable" else 3), kind)
        require(all(ORIGIN in t for t in ext), kind)


def determinant(a):
    if len(a) == 1:
        return a[0][0]
    return sum((-1)**i * x * determinant([r[:i]+r[i+1:] for r in a[1:]])
               for i, x in enumerate(a[0]))


def routes():
    # Coordinates in the basis (u,0),(v,0),(0,u),(0,v).
    macro = [(1, 0, 0, 0), (2, 0, 1, 0), (0, 1, 1, 0),
             (0, 3, 0, 1), (-5, 5, 1, 1)]
    require(abs(determinant(macro[:4])) == 1, "lattice index")
    require(all(determinant(t) for t in combinations(macro, 4)), "directions")

    def mul(x, y):
        a, b = x
        c, d = y
        return a*c+b*d, a*d+b*c-b*d

    def uv(p, q):
        return p+2*q, p-q

    physical = [(uv(a, b), uv(c, d)) for a, b, c, d in macro]
    require(all(mul(x, w) != mul(y, z)
                for (x, y), (z, w) in combinations(physical, 2)), "parallel")
    # Signed horizontal steps in triangular coordinates.
    indices = (0, 0, 1, 1, 2, 3, 3, 4, 4, 5)
    first = (5, 3, 9)
    require(tuple(indices[i] for i in first) == (3, 1, 5), "ports")
    cases = 0
    for start, end in product(first, repeat=2):
        n = 40 + ((end+5-start-39) % 10)
        ids = [(start+i) % 10 for i in range(n)]
        require(ids[-1] == (end+5) % 10, "terminal assignment")
        require(2 not in (start % 5, end % 5), "terminal vertical step")
        projected = [indices[i] for i in ids]
        require(all((b-a) % 6 in (0, 1)
                    for a, b in zip(projected, projected[1:])), "turn")
        for i, j in combinations(range(n), 2):
            if j == i+1:
                continue
            middle = ids[i+1:j]
            if len(middle) >= 4:
                require(len({x % 5 for x in middle[:4]}) == 4, "middle")
            else:
                require(max(i, n-j-1) >= 4, "no compensation block")
                require(ids[i+1] % 5 not in (ids[i] % 5, ids[j] % 5),
                        "lost free parameter")
            cases += 1
    return cases


def check():
    print("Square interval partition:", check_table(), "intervals")
    projected_rays()
    print("Square wiring:", routes(), "same-wire nonadjacent pairs")
    n, size = check_patches()
    print(f"Square background: {n} verified patches, {size} replacement tiles")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--build", action="store_true",
                     help="regenerate witness file before checking (python-sat)")
    args = cli.parse_args()
    if args.build:
        build()
    check()
