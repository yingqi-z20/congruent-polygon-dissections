"""Verify the dual polynomial directly with ball arithmetic.
The numerical SDP search and its linear-algebra libraries are not used.
"""

from collections import defaultdict
from math import factorial, comb
from flint import arb, acb, ctx
import json


def unit(k, m):
    return acb(0, 2 * arb.pi() * k / m).exp()


def avg(i, j):
    if (i - j) % 9:
        return arb(0)
    s = arb(0)
    for a in range(i + 1):
        for b in range(j + 1):
            s += (
                unit(a - b, 9).real
                * comb(i, a)
                * comb(j, b)
                * factorial(a + b)
                * factorial(i + j - a - b)
            )
    return 2 * s / factorial(i + j + 2)


def evaluate(doc, maps, poly, rad):
    R = defaultdict(acb)
    scale = doc["scale"]
    assert type(scale) is int and scale > 0
    d = doc["degree"]
    value = arb(0)
    for i, j, s, c in doc["f"]:
        assert s in [0, 1] and i >= j >= 0 and i + j <= d
        a = acb(0, -c) / scale if s else acb(c) / scale
        for pos, (y, u, t) in enumerate([poly] + maps):
            for k in range(i + 1):
                for l in range(j + 1):
                    b = (
                        a
                        * comb(i, k)
                        * comb(j, l)
                        * (y ** (i - k))
                        * (y.conjugate() ** (j - l))
                        * u**k
                        * u.conjugate() ** l
                    )
                    if pos == 0:
                        value += len(maps) * b.real * avg(k, l)
                    elif not t:
                        R[k, l] += b
                    else:
                        R[l, k] += b
    P = [(k, n - k) for n in range(d // 2 + 1) for k in range(n + 1)]
    for sq in doc["squares"]:
        assert len(sq) == len(P)
        terms = [(k, l, acb(a, b) / scale) for (k, l), (a, b) in zip(P, sq)]
        for k, l, a in terms:
            for i, j, b in terms:
                R[k + j, l + i] -= a * b.conjugate()
    # Only the real part is used. Collect conjugate monomials.
    cost = arb(0)
    for k in range(d + 1):
        for l in range(min(k, d - k) + 1):
            v = abs(R[k, l].real) if k == l else abs(R[k, l] + R[l, k].conjugate())
            cost += v * rad ** (k + l)
    return value, cost


def check81(doc, width=0):
    x = arb(0, width)
    y = acb(x, arb(1) / 6 + x)
    r = unit(4, 9)
    q = unit(81, 360)
    maps = [(acb(0), u, 0) for u in (acb(1), r, r.conjugate())]
    maps.extend([(y, q, 0), (y.conjugate(), q.conjugate(), 1)])
    return evaluate(doc, maps, (acb(x), acb(1), 0), 1 + width)


if __name__ == "__main__":
    ctx.prec = 160
    with open("dual81.json") as inp:
        doc = json.load(inp)
    for e in [0, arb(1) / 2**18]:
        z, u = check81(doc, e)
        print("width", e, "rhs", z, "abs_error_upper", u.upper())
        assert z + u < 0
