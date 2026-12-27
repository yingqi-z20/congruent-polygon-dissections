"""Integral circulation improvement for the finite window in the proof.

The routine needs a feasible integral flow with prescribed divergence.
It preserves the divergence, and terminates with the cycle inequality.
It does not claim to minimize a nonseparable convex objective globally.
"""
from __future__ import annotations

from dataclasses import dataclass
from collections import defaultdict


@dataclass(frozen=True)
class Edge:
    tail: int
    head: int
    lo: int
    hi: int
    # A None box marks an uncharged edge. Other labels are nonnegative.
    box: int | None
    displacement: tuple[int, ...]


@dataclass(frozen=True)
class Arc:
    tail: int
    head: int
    edge: int
    sign: int
    length: int
    cost: int


def gradient(edges, flow, initial, threshold):
    """Return twice the objective and the cost of every reference edge."""
    moment = defaultdict(int)
    for e, x, f in zip(edges, flow, initial):
        if e.box is not None:
            for j, delta in enumerate(e.displacement):
                moment[e.box, j] += delta*(x-f)
    vector = {key: val-min(threshold, max(-threshold, val))
              for key, val in moment.items()}
    costs = []
    for e in edges:
        costs.append(sum(delta*vector.get((e.box, j), 0)
                         for j, delta in enumerate(e.displacement)))
    return sum(x*x for x in vector.values()), tuple(costs)


def residual(edges, flow, costs):
    """A unit in the direction of a residual arc is subtracted."""
    for i, (e, x, c) in enumerate(zip(edges, flow, costs)):
        length = int(e.box is not None)
        if x > e.lo:
            yield Arc(e.tail, e.head, i, 1, length, c)
        if x < e.hi:
            yield Arc(e.head, e.tail, i, -1, length, -c)


def violates(path, bound):
    return 2*sum(a.cost for a in path) > bound*sum(a.length for a in path)**2


def simple_component(path, bound):
    """A violating walk contains at least one violating simple cycle."""
    stack = []
    position = {path[0].tail: 0}
    for a in path:
        if a.head in position:
            i = position[a.head]
            cycle = tuple(stack[i:])+(a,)
            if violates(cycle, bound):
                return cycle
            while len(stack) > i:
                del position[stack.pop().head]
        else:
            stack.append(a)
            position[a.head] = len(stack)
    raise ArithmeticError("a violating walk had no violating component")


def find_cycle(arcs, bound):
    """Find a short violating walk by number of edges and charged edges."""
    vertices = sorted({v for a in arcs for v in (a.tail, a.head)})
    for root in vertices:
        best = {(root, 0): (0, ())}
        for _ in range(len(vertices)):
            nxt = {}
            for a in arcs:
                for (v, count), (value, path) in best.items():
                    if v != a.tail:
                        continue
                    t, total = count+a.length, value+a.cost
                    key = (a.head, t)
                    if key not in nxt or nxt[key][0] < total:
                        nxt[key] = total, path+(a,)
                    if a.head == root and 2*total > bound*t*t:
                        return simple_component(path+(a,), bound)
            if not nxt:
                break
            best = nxt
    return None


def improve(edges, feasible, initial, threshold):
    """Return a locally certified integral flow and its decreasing energy log."""
    edges, flow, initial = tuple(edges), list(feasible), tuple(initial)
    if len(edges) != len(flow) or len(flow) != len(initial) or threshold < 0:
        raise ValueError("inconsistent window")
    if any(not (e.lo <= x <= e.hi) for e, x in zip(edges, flow)):
        raise ValueError("starting flow outside its capacity interval")
    bound = max((sum(z*z for z in e.displacement)
                 for e in edges if e.box is not None), default=0)
    history = []
    while True:
        energy, costs = gradient(edges, flow, initial, threshold)
        if history and history[-1] <= energy:
            raise ArithmeticError("nondecreasing energy")
        history.append(energy)
        cycle = find_cycle(tuple(residual(edges, flow, costs)), bound)
        if cycle is None:
            return tuple(flow), tuple(history)
        for a in cycle:
            flow[a.edge] -= a.sign
