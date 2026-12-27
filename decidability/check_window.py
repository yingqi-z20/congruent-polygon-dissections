"""Independent cycle enumeration and basic consistency tests for window_flow."""
from random import Random

from window_flow import Edge, gradient, residual, improve, find_cycle, violates


def divergence(edges, f, n):
    totals = [0]*n
    for e, x in zip(edges, f):
        totals[e.tail] += x
        totals[e.head] -= x
    return tuple(totals)


def brute(arcs, bound, n):
    def extend(path, vertices, charge, cost):
        v = vertices[-1]
        for a in arcs:
            if a.tail != v:
                continue
            t, val = charge+a.length, cost+a.cost
            if a.head == vertices[0]:
                if 2*val > bound*t*t:
                    return path+(a,)
            elif a.head > vertices[0] and a.head not in vertices:
                result = extend(path+(a,), vertices+(a.head,), t, val)
                if result is not None:
                    return result
        return None
    for u in range(n):
        result = extend((), (u,), 0, 0)
        if result is not None:
            return result
    return None


def check():
    rng = Random(8370107)
    counts = dict(windows=0, violations=0, improvements=0, uncharged_detours=0)
    for i in range(700):
        n = rng.randrange(2, 7)
        d = rng.randrange(2, 5)
        coords = [tuple(rng.randrange(-2, 3) for _ in range(d)) for _ in range(n)]
        edges, x, f = [], [], []
        for _ in range(rng.randrange(4, 13)):
            u, v = rng.randrange(n), rng.randrange(n)
            delta = tuple(y-z for y, z in zip(coords[v], coords[u]))
            box = rng.choice((None, None, 1, 2, 3))
            e = Edge(u, v, rng.randrange(-2, 1), rng.randrange(1, 4), box, delta)
            edges.append(e)
            x.append(rng.randint(e.lo, e.hi))
            f.append(rng.randint(-3, 3))
        r = rng.randrange(4)
        bound = max([0]+[sum(a*a for a in e.displacement)
                          for e in edges if e.box is not None])
        before, c = gradient(edges, x, f, r)
        arcs = tuple(residual(edges, x, c))
        found = find_cycle(arcs, bound)
        oracle = brute(arcs, bound, n)
        if bool(found) != bool(oracle):
            raise ArithmeticError(("oracle mismatch", i))
        if found:
            if (not violates(found, bound) or len({a.tail for a in found}) != len(found)
                or any(a.head != b.tail for a, b in zip(found, found[1:]+found[:1]))):
                raise ArithmeticError(("invalid cycle", i))
            counts["violations"] += 1
            counts["uncharged_detours"] += int(any(a.length == 0 for a in found))
        y, log = improve(edges, x, f, r)
        after, c = gradient(edges, y, f, r)
        if (before != log[0] or after != log[-1] or
            divergence(edges, x, n) != divergence(edges, y, n) or
            any(not (e.lo <= v <= e.hi) for e, v in zip(edges, y)) or
            brute(tuple(residual(edges, y, c)), bound, n) is not None):
            raise ArithmeticError(("bad update", i))
        counts["windows"] += 1
        counts["improvements"] += len(log)-1
    if counts["uncharged_detours"] < 10:
        raise ArithmeticError("not enough detour tests")
    return counts


if __name__ == "__main__":
    print(check())
