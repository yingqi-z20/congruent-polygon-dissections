"""Exact checks for 三十阶整数配平.md. All polynomials use ascending powers of g."""

from collections import Counter

ONE = (1, 0, 0, 0)
G = (0, 1, 0, 0)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def scale(x, n):
    return tuple(a * n for a in x)


def mul(x, y):
    assert len(x) == len(y) == 4
    h = [0] * 7
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            h[i + j] += a * b
    for k in (6, 5, 4):
        q = h[k]
        for j, a in enumerate((-1, 4, 4, -1)):
            h[k - 4 + j] += q * a
    return tuple(h[:4])


def square(x):
    return mul(x, x)


def parity(x):
    return sum((a & 1) << i for i, a in enumerate(x))


def field_check():
    # Polynomial multiplication in F2[g] modulo g^4 + g^3 + 1.
    def product(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            y >>= 1
            x <<= 1
            if x & 16:
                x ^= 25
        return z

    elements = set(range(16))
    units = elements - {0}
    for x in units:
        assert {product(x, y) for y in units} == units
    sqrt = {product(x, x): x for x in elements}
    assert len(sqrt) == 16
    roots = [x for x in units if product(x, x ^ 2) == 1]
    assert len(roots) == 2 and product(*roots) == 1
    for x in roots:
        orbit = [1]
        for _ in range(15):
            orbit.append(product(orbit[-1], x))
        assert set(orbit[:-1]) == units and orbit[-1] == 1
    points = [(a, b) for a in elements for b in elements]
    diagonal = {(i, i) for i in elements}
    for a, b in points:
        x, y = a, b
        orbit = set()
        for _ in range(15):
            orbit.add((x, y))
            x, y = product(x, roots[0]), product(y, roots[1])
        r = sqrt[product(a, b)]
        if a and b:
            assert orbit & diagonal == {(r, r)}
        elif a or b:
            assert len(orbit) == 15 and orbit.isdisjoint(diagonal)
        for c, d in points:
            assert (r ^ sqrt[product(c, d)] ^ sqrt[product(a ^ c, b ^ d)]
                    == sqrt[product(a, d) ^ product(b, c)])
    print("模二检验通过，256 个元素，65,536 对参数。")


def sectors(n, k, a, b, c, d):
    """Input a=2A, b=2B, c=2C, d (before multiplying by k/2).

    For n=10 the mother vertex with positive imaginary part is D V w.
    For n=15 that vertex is D V. D=(k/2)d in both cases.
    """
    assert (n, k) in ((10, 22), (10, 26), (15, 22))
    p = k // 2
    D = scale(d, p)
    if n == 10:
        twice_k = mul(add(G, scale(ONE, -1)), D)
        r = 2 if k == 22 else 1
        factor = add(square(G), scale(ONE, -1))
    else:
        twice_k = mul(G, D)
        r = 3
        factor = mul(G, add(G, scale(ONE, 2)))
    area = add(add(square(a), scale(square(b), -1)), square(c))
    assert scale(area, p) == scale(mul(factor, square(D)), r)
    classes = Counter([parity(a), parity(b), parity(c)] * p + [parity(twice_k)] * r)
    assert all(not (v % 2) for u, v in classes.items() if u)
    return twice_k


if __name__ == "__main__":
    field_check()

