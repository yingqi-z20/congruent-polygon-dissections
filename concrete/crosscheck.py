"""Second proof for the two 14-part datasets. No imported certificate code.

Rebuild the global motions in rectangular coordinates over Z[sqrt(D)].
Triangulate one copy, then check containment, separation and total area.
The sweep compares exact ranks. No tolerances, rasterization or edge ledger.
"""
from functools import cmp_to_key, cache
from pathlib import Path


def require(test, message):
    if not test:
        raise ValueError(message)


def add(p, q):
    return p[0] + q[0], p[1] + q[1]


def sub(p, q):
    return p[0] - q[0], p[1] - q[1]


def mul(p, q, d):
    return p[0]*q[0] + d*p[1]*q[1], p[0]*q[1] + p[1]*q[0]


def div(p, k):
    require(p[0] % k == p[1] % k == 0, 'nonintegral rotation')
    return p[0]//k, p[1]//k


def sign(p, d):
    a, b = p
    if a == 0:
        return (b > 0) - (b < 0)
    if a < 0:
        return -sign((-a, -b), d)
    if b >= 0 or a*a > d*b*b:
        return 1
    return -1  # D is nonsquare


def det(a, b, c, d):
    return sub(mul(sub(b[0], a[0]), sub(c[1], a[1]), d),
               mul(sub(c[0], a[0]), sub(b[1], a[1]), d))


def edges(poly):
    return zip(poly, poly[1:]+poly[:1])


def triangulate(poly, d):
    require(len(poly) >= 3 and len(set(poly)) == len(poly), 'bad polygon')
    while len(poly) > 3:
        for i in range(len(poly)):
            tri = (poly[i-1], poly[i], poly[(i+1) % len(poly)])
            if sign(det(*tri, d), d) <= 0:
                continue
            if any(all(sign(det(a, b, p, d), d) >= 0 for a, b in edges(tri))
                   for p in poly if p not in tri):
                continue
            yield tri
            poly = poly[:i] + poly[i+1:]
            break
        else:
            raise ValueError('ear clipping failed')
    require(sign(det(*poly, d), d) > 0, 'bad triangle')
    yield tuple(poly)


def load(n, src):
    # Decagon axes: (4 Re z, 4 Im z / sin(36 degrees)).
    # Dodecagon axes: (Re z, Im z).
    def point(a, b, c, e):
        if n == 10:
            return (4*a+2*b+c+3*e, 2*b+c+e), (4*c+2*e, 2*e)
        return (a, b), (c, e)

    @cache
    def rotate(p, j):
        if j == 0:
            return p
        x, y = rotate(p, j-1)
        if n == 10:
            # cos = (1+sqrt(5))/4, sin^2 = (5-sqrt(5))/8
            return (div(sub(mul((2, 2), x, 5), mul((5, -1), y, 5)), 8),
                    add(x, div(mul((1, 1), y, 5), 4)))
        return (div(sub(mul((0, 1), x, 3), y), 2),
                div(add(x, mul((0, 1), y, 3)), 2))

    def reflect(p):
        return p[0], (-p[1][0], -p[1][1])

    def images(p):
        if n == 10:
            yield from (rotate(p, j) for j in range(10))
            q = add(p[0], (8, 0)), p[1]
            for j in (0, 5):
                yield rotate(q, j)
                yield rotate(reflect(q), j+2)
        else:
            for j in (0, 3, 6, 9):
                yield rotate(p, j)
                yield rotate(reflect(p), j)
            x, y = rotate(p, 1)
            q = add(x, (12, 0)), y
            for j in (0, 4, 8):
                yield rotate(q, j)
                yield rotate(reflect(q), j+2)

    v = ((-28, 28), (0, 0)) if n == 10 else ((42, 0), (84, -42))
    frame = [rotate(v, j) for j in range(n)]
    d = 5 if n == 10 else 3
    copies = [[] for _ in range(14)]
    for line in src.read_text(encoding='ascii').splitlines():
        row = list(map(int, line.split()))
        require(len(row) % 4 == 0, 'short row')
        poly = [point(*row[i:i+4]) for i in range(0, len(row), 4)]
        for tri in triangulate(poly, d):
            moved = list(zip(*(images(p) for p in tri), strict=True))
            for dest, t in zip(copies, moved, strict=True):
                area = det(*t, d)
                if sign(area, d) < 0:
                    t = t[::-1]
                require(det(*t, d) == det(*tri, d), 'area changed under motion')
                dest.append(t)
    return d, frame, copies


def audit(n, src):
    d, frame, copies = load(n, src)
    triangles = [t for copy in copies for t in copy]
    points = {p for t in triangles for p in t}
    for p in points:
        require(all(sign(det(a, b, p, d), d) >= 0 for a, b in edges(frame)),
                'outside the frame')

    def ranks(axis):
        values = {p[axis] for p in points}
        order = sorted(values, key=cmp_to_key(lambda x, y: sign(sub(x, y), d)))
        return {v: i for i, v in enumerate(order)}

    rx, ry = ranks(0), ranks(1)

    def box(t):
        x = [rx[p[0]] for p in t]
        y = [ry[p[1]] for p in t]
        return min(x), max(x), min(y), max(y), t

    def separated(t, u):
        return any(all(sign(det(a, b, p, d), d) <= 0 for p in u)
                   for a, b in edges(t))

    area = (0, 0)
    active = []
    pairs = 0
    for left, right, lo, hi, tri in sorted(map(box, triangles)):
        active = [r for r in active if r[0] > left]
        for _, low, high, other in active:
            if low < hi and lo < high:
                pairs += 1
                require(separated(tri, other) or separated(other, tri),
                        'triangles overlap')
        active.append((right, lo, hi, tri))
        area = add(area, det(*tri, d))
    for a, b in edges(frame):
        area = sub(area, det(((0, 0), (0, 0)), a, b, d))
    require(area == (0, 0), 'incorrect total area')
    print(f'{n}/14 | {len(triangles)} triangles, {len(points)} distinct vertices, '
          f'{pairs} box pairs | containment, separation and area OK')


if __name__ == '__main__':
    for sides in (10, 12):
        audit(sides, Path(__file__).parent / f'{sides}-14' / 'polygons.txt')
