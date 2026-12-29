"""Independent verification of the order-270 candidate. No mesh or SAT code."""

from itertools import product
from flint import arb, acb, ctx
from dual_check import unit
import json


def options(a):
    # All binary triples-of-rotates assignments on a D9 orbit.
    out = []
    for f in product((0, 1), repeat=9):
        y = tuple(f[(i - a) % 9] + f[i] + f[(i + a) % 9] for i in range(9))
        if max(y) == 1 or not any(y):
            out.append((f, y))
    return [(f + g, y) for f, y in out for g, b in out if b == y]


def check(doc, width):
    x0, y0, L = doc
    z = acb(x0, y0) / (2**26)
    r = [unit(j, 9) for j in range(9)]
    bound = (arb.pi() / 9).cos()
    u = unit(31, 270)
    c = arb(0, width)
    t = unit(161, 270) / 6 + acb(c, c)
    c = arb(0)
    table = options(2)
    assert len(table) == 37
    data = list(L)

    def node(z, back):
        mask, claim = data.pop()
        assert 0 <= mask < 2**36 and claim in (1, 2, 3)
        # The common centre is fixed at zero. The claim is shared by all 18 positions.
        if claim == 1:
            assert all(any((-(v * z - c) * b).real > bound for b in r) for v in r)
        if claim == 2:
            assert all(all((-(v * z - c) * b).real < bound for b in r) for v in r)
        allowed = [{0, 1} for _ in range(36)]
        for h in range(36):
            if (mask >> h) & 1:
                i = h % 9
                q, d = (u, t) if (h // 9) % 2 == 0 else (u.conjugate(), t.conjugate())
                p = z * q + d / r[i] if h < 18 else (z - d / r[i]) / q
                allowed[h] = node(p, (h + 18) % 36)
        values = set()
        for f, y in table:
            if any(b not in a for b, a in zip(f, allowed[:18])):
                continue
            for mother in range(2):
                if not (claim >> mother) & 1:
                    continue
                matches = [
                    [
                        (x, v)
                        for x in allowed[j + 18]
                        for v in allowed[j + 27]
                        if x + v + y[j] == mother
                    ]
                    for j in range(9)
                ]
                if all(matches):
                    if back < 18:
                        values.add(f[back])
                    else:
                        values.update(
                            pair[(back - 18) // 9] for pair in matches[back % 9]
                        )
        return values

    assert not node(z, 0)
    assert not data
    print("width", width, "nodes", len(L), "root has no extension")


if __name__ == "__main__":
    ctx.prec = 128
    with open("tree270.json") as inp:
        doc = json.load(inp)
    for v in [0, arb(1) / 2**12]:
        check(doc, v)
