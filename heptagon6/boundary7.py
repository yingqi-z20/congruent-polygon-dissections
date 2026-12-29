"""Exact vertex and parallel-section tests for 母边薄带.md.

An incidence is (role, sign, j), where role is +1 for a domino (a)
and -1 for its displaced single site (b). Angles are in pi/28 units.
"""
from itertools import product

if not __debug__:
    raise RuntimeError('Enable assertions')


def angle(role, sign, j, t):
    return (sign*t-8*j+(28 if role < 0 else 0)) % 56


def covers(s, b, t, low, high):
    # All locally allowed triples hitting the seven sites at a fixed A.
    # Keep the other end as a label even though it is on another orbit.
    by_site = [[] for _ in range(7)]
    for role, sign, j in product((1, -1), (1, -1), range(7)):
        alpha = angle(role, sign, j, t)
        if not low <= alpha <= high:
            continue
        sites = {(j-s) % 7, (j+s) % 7} if role == 1 else {(j+sign*b) % 7}
        for i in sites:
            by_site[i].append((sites, (role, sign, j)))

    def finish(free, labels):
        if not free:
            yield labels
            return
        for sites, label in by_site[min(free)]:
            if sites <= free:
                yield from finish(free-sites, labels+[label])
    return finish(set(range(7)), [])


def transitions(s, b, t):
    # For paths growing in the 18 direction, give both ends of a link
    # the label seen at its left endpoint. A transition is (left,right).
    edges = set()
    for cover in covers(s, b, t, 18, 46):
        left, right = [], []
        for h in cover:
            a = angle(*h, t)
            role, sign, j = h
            if a == 18:
                right.append(h)
            if a == 46:
                left.append((-role, sign, j))
        edges.add((tuple(sorted(left)), tuple(sorted(right))))
    return edges


def reachable(edges):
    current = frozenset([()])
    seen = {}
    while current not in seen:
        seen[current] = len(seen)
        current = frozenset(v for u, v in edges if u in current)
    k = seen[current]
    bits = [int(() in layer) for layer in seen]
    return ''.join(map(str, bits[:k])), ''.join(map(str, bits[k:]))


def run():
    eliminated = set()
    for s in range(1, 4):
        for b in range(4):
            def vertex(t):
                return next(covers(s, b, t, 18, 38), None) is not None
            full = [j for j in range(14) if vertex(4*j)]
            single = [j for j in range(14) if vertex(4*j+2)
                      and j not in full and (j+1) % 14 not in full]
            assert all(vertex(4*j-2) and vertex(4*j+2) for j in full)
            print('s,b', s, b, 'intervals', full, 'isolated indices', single)
            for t in range(2, 56, 4):
                if not vertex(t):
                    continue
                edges = transitions(s, b, t)
                prefix, cycle = reachable(edges)
                if '1' not in cycle:
                    assert '1' not in prefix[1:]
                if '11' not in prefix+cycle+cycle:
                    eliminated.add((s, b, t))
                    print('  excludes', t, 'prefix', repr(prefix), 'cycle', cycle)
                    assert all(not (u and v) for u, v in edges) or (s, b, t) == (3, 2, 46)
    assert eliminated == {(1, 1, 34), (2, 2, 54), (3, 1, 46),
                          (3, 2, 46), (3, 3, 46)}


if __name__ == '__main__':
    run()
