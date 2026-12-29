"""Exact limiting tests for the order-three placement near pi/3.

Write j = sqrt(-3). Store x + j*y as (x,y). After factoring the rotation
out of each observation, each summand is a multiple of exp(i*pi*k/3)
times exp(i*a*sigma) (1+i*b*d/r) or lambda * exp(i*a*sigma).
Only the Python standard library is needed.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path


def check(cond):
    if not cond:
        raise ValueError("failed proof obligation")


def read():
    groups = {}
    for line in Path(__file__).with_name("critical3.txt").read_text().splitlines():
        if line.startswith("[") and line.endswith("]"):
            group = line[1:-1]
            check(group not in groups)
            groups[group] = {}
            continue
        w, k, b = line.split()
        path = () if w == '0' else tuple(int(t, 16)-1 for t in w)
        check(all(0 <= e < 12 for e in path))
        check(all((e-f) % 12 != 6 for e, f in zip(path, path[1:])))
        key = path, int(k)
        check(key not in groups[group] and 0 <= key[1] < 3 and b in ('0', '1'))
        groups[group][key] = int(b)
    check(list(groups) == ["large", "negative", "zero"])
    return groups


def patterns():
    for i, j in product(range(3), repeat=2):
        yield (1,)*3, tuple(int(k in (i, 3+j)) for k in range(12))
    for m in product(range(3), repeat=3):
        yield tuple(int(x > 0) for x in m), (0,)*6 + tuple(
            int(x == b) for b in (1, 2) for x in m)


def boolean(rows):
    nodes = {}
    for (path, k), b in rows.items():
        for i in range(len(path)+1):
            nodes.setdefault(path[:i], {})
        nodes[path][k] = b
    allowed = {}
    for path in sorted(nodes, key=len, reverse=True):
        values = set()
        for inside, edges in patterns():
            if all(inside[k] == b for k, b in nodes[path].items()) and all(
                b in allowed.get(path+(e,), (0, 1)) for e, b in enumerate(edges)
            ):
                values.add(edges[(path[-1]+6) % 12] if path else 1)
        allowed[path] = values
    check(not allowed[()])
    return len(nodes), max(map(len, nodes))


def root(i):
    a, b = [(2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1)][i % 6]
    return Q(a, 2), Q(b, 2)


def calc(key, center=Q(1, 4)):
    # d/dh at h=0 along sigma=sqrt(3)*h, d/r=-tan(sigma/2).
    path, k = key
    x = y = dx = dy = Q(0)
    power = 0
    for e in path:
        eps = 1 if e % 6 < 3 else -1
        direct = e < 6
        if direct:
            power += eps
        a, b = root(2*(eps-e % 3)-power)
        if not direct:
            a, b = -a, -b
        x += a
        y += b
        rate = power-Q(eps, 2)
        dx -= 3*b*rate
        dy += a*rate
        if not direct:
            power -= eps
    a, b = root(-2*k-power)
    x += a*center
    y += b*center
    dx -= 3*b*power*center
    dy += a*power*center
    return (x, y), (dx, dy), power


def sub(a, b):
    return a[0]-b[0], a[1]-b[1]


def dot(a, b):
    return a[0]*b[0]+3*a[1]*b[1]


def large(rows):
    n = 12, -1
    # Root phase 1/3, u phase 2/3. Compare all 2*4 gaps at L=3/40.
    inside, outside = [], []
    for key, need in rows.items():
        v, _, i = calc(key)
        phase = (1+2*i+key[1]) % 3
        (inside if need else outside).append((dot(v, n), int(phase != 0)))
    check(len(inside) == 2 and len(outside) == 4)
    gaps = []
    for (ai, bi), (ao, bo) in product(inside, outside):
        check(bo >= bi)
        a = ao-ai
        b = (bo-bi)*Q(8, 9)*Q(3, 40)
        check(a > 0 or b*b*dot(n, n) > a*a)
        gaps.append((a, b))
    check(dot(n, n) == 147)
    check(set(b for a, b in gaps) == {0, Q(1, 15)})
    check(min(a for a, b in gaps if b == 0) == Q(9, 8))
    check(min(a for a, b in gaps if b != 0) == -Q(3, 4))
    for a, b in gaps:
        check(a > 0 and a*a > Q(4, 1000)**2 * 147 or
              b > Q(4, 1000) and (b-Q(4, 1000))**2 * 147 > a*a)
    print("  min constant by slope at L=3/40",
          [(str(b), str(min(a for a, s in gaps if s == b))) for b in sorted({s for a, s in gaps})])


def small(name, rows):
    if name == 'negative':
        n, anchor = (3, 5), ((), 2)
    else:
        n, anchor = (-1, -12), ((10, 3), 0)
    check(rows[anchor])
    val, der, _ = calc(anchor)
    ties, ins, outs = [], [], []
    for key, need in rows.items():
        if key == anchor:
            continue
        a, da, _ = calc(key)
        v = dot(sub(a, val), n)
        if need:
            check(v < 0 and v*v > Q(3, 40)**2 * dot(n, n))
            ins.append(-v)
        elif v:
            check(v > 0)
            outs.append(v)
        else:
            # Equality as complex vectors for ALL lambda at sigma=d=0.
            check(a == val and calc(key, 0)[0] == calc(anchor, 0)[0])
            if name == "negative":
                # For 41 the difference is omega^2 (t+u*conj(t)) in the
                # original frame. Its projection has the sign of -(sin+d*cos/r).
                check(key == ((3, 0), 2))
                check(dot((-n[0]+3*n[1], -n[0]-n[1]), (0, -1)) > 0)
            else:
                check(dot(sub(da, der), n) > 0)
                print("  tie", ''.join(format(e+1, 'x') for e in key[0]), key[1],
                      "derivative", dot(sub(da, der), n))
            ties.append(key)
    check(len(ties) == (1 if name == 'negative' else 4))
    check(min(ins)**2 > dot(n, n)*Q(81, 1000)**2)
    check(min(outs)**2 > dot(n, n)*Q(72, 1000)**2)
    print("  norm^2", dot(n, n), "min in", min(ins), "min out", min(outs),
          "ties", len(ties))


if __name__ == "__main__":
    for name, rows in read().items():
        count, depth = boolean(rows)
        print(name, "observations", len(rows), "nodes", count, "depth", depth, "UNSAT")
        if name == "large":
            large(rows)
        else:
            small(name, rows)
