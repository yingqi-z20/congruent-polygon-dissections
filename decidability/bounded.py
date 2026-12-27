#!/usr/bin/env python3
"""Emit the exact bounded decision problem as SMT-LIB QF_NRA.

Only Python's standard library is needed to emit an instance. Triangles are
numbered 0..t-1, their corners 0..2, copies 0..k-1. The regular polygon has
circumradius 1 and initial vertex (1,0). The first copy is the prototype.
Optional pins are exact rational test data, not hints to a solver.
"""
from __future__ import annotations

import argparse
from collections.abc import Iterator, Mapping
from fractions import Fraction
import json
from pathlib import Path

Point = tuple[str, str]
Tri = tuple[Point, Point, Point]


def number(value: str | int | Fraction) -> str:
    if isinstance(value, (float, bool)):
        raise TypeError("Use strings for exact rational numbers.")
    q = Fraction(value)
    num = str(abs(q.numerator))
    if q.denominator != 1:
        num = f"(/ {num} {q.denominator})"
    return f"(- {num})" if q < 0 else num


def cross(p: Point, q: Point) -> str:
    return f"(- (* {p[0]} {q[1]}) (* {p[1]} {q[0]}))"


def delta(p: Point, q: Point) -> Point:
    return f"(- {p[0]} {q[0]})", f"(- {p[1]} {q[1]})"


def orient(p: Point, q: Point, r: Point) -> str:
    return cross(delta(q, p), delta(r, p))


def point(name: str) -> Point:
    return f"{name}x", f"{name}y"


def triangle(i: int, j: int) -> Tri:
    return tuple(point(f"p{i}_{j}_{a}") for a in range(3))


def equals_any(p: Point, points: list[Point]) -> str:
    return "(or " + " ".join(
        f"(and (= {p[0]} {x}) (= {p[1]} {y}))" for x, y in points
    ) + ")"


def sum_terms(terms: list[str]) -> str:
    if len(terms) == 1:
        return terms[0]
    return "(+ " + " ".join(terms) + ")"


def generate(n: int, k: int, t: int, *,
             pins: Mapping[str, str | int | Fraction] | None = None,
             get_model: bool = False) -> Iterator[str]:
    """Stream a conjunction of degree <=2 real polynomial conditions."""
    if n < 3 or k < 1 or t < 1:
        raise ValueError("Need n >= 3, k >= 1, t >= 1.")
    yield f"; n={n} k={k} t={t}. 'unsat' rules out this budget only."
    yield "(set-logic QF_NRA)"
    if get_model:
        yield "(set-option :produce-models true)"
    left = dict(pins or {})

    def declare(*names: str) -> Iterator[str]:
        for name in names:
            yield f"(declare-fun {name} () Real)"
            if name in left:
                yield f"(assert (= {name} {number(left.pop(name))}))"

    yield "; Vertices are successive rotations by (c,s), strictly CCW convex."
    yield from declare("c", "s")
    yield "(assert (= (+ (* c c) (* s s)) 1))"
    yield "(assert (> s 0))"
    if n in (3, 4, 6):
        yield f"(assert (= (* 2 c) {number({3:-1, 4:0, 6:1}[n])}))"
    vertices = [point(f"v{i}") for i in range(n)]
    for v in vertices:
        yield from declare(*v)
    yield "(assert (= v0x 1))"
    yield "(assert (= v0y 0))"
    sides = [(v, vertices[(i+1) % n]) for i, v in enumerate(vertices)]
    for i, (v, w) in enumerate(sides):
        yield f"(assert (= {w[0]} (- (* c {v[0]}) (* s {v[1]}))))"
        yield f"(assert (= {w[1]} (+ (* s {v[0]}) (* c {v[1]}))))"
        # v_1 has strictly largest x-coordinate among v_1,...,v_(n-1)
        # except for v_(n-1), and v_j != v_0 for j != 0.
        if i:
            yield f"(assert (< {v[0]} 1))"
            yield f"(assert (<= {v[0]} c))"

    yield "; Orthogonal maps with either determinant sign. Copy 0 is fixed."
    all_triangles: list[Tri] = []
    for i in range(k):
        if i:
            a, b, d, e, tx, ty = (f"{letter}{i}" for letter in "abdetu")
            yield from declare(a, b, d, e, tx, ty)
            yield f"(assert (= (+ (* {a} {a}) (* {b} {b})) 1))"
            yield (f"(assert (or (and (= {d} (- {b})) (= {e} {a})) "
                   f"(and (= {d} {b}) (= {e} (- {a})))))")
            if k*t == n-2:
                # Every triangle has circumcenter (0,0). Its first image
                # determines a rotation or reflection of the ambient n-gon.
                yield f"(assert (= {tx} 0))"
                yield f"(assert (= {ty} 0))"
                yield f"(assert {equals_any((a, d), vertices)})"
        for j in range(t):
            tri = triangle(i, j)
            all_triangles.append(tri)
            for (x, y), (xx, yy) in zip(tri, triangle(0, j)):
                yield from declare(x, y)
                if i:
                    yield f"(assert (= {x} (+ (* {a} {xx}) (* {b} {yy}) {tx})))"
                    yield f"(assert (= {y} (+ (* {d} {xx}) (* {e} {yy}) {ty})))"
                for p, q in sides:
                    yield f"(assert (>= {orient(p, q, (x, y))} 0))"
            if not i:
                yield f"(assert (> {orient(*tri)} 0))"

    yield "; All polygon vertices must occur among the triangle vertices."
    corners = [p for tri in all_triangles for p in tri]
    for v in vertices:
        yield f"(assert {equals_any(v, corners)})"
    if (k*t < n-2 or (k >= 3 and k*t < n)
            or ((2*n) % k and (k-1)*t < n-3)):
        yield "; Excluded by the angle and two-circle bounds in Theorem 3."
        yield "(assert false)"
    if k*t == n-2:
        yield "; The angle sum is exhausted by the n polygon corners."
        for p in corners:
            yield f"(assert {equals_any(p, vertices)})"
    if not pins:
        yield "; Relabel a triangle incident to the start of the first side."
        yield "(assert (= p0_0_0x v0x))"
        yield "(assert (= p0_0_0y v0y))"
        yield f"(assert (= {orient(*sides[0], triangle(0, 0)[1])} 0))"

    yield "; A nonzero separating normal permits shared boundary segments."
    for u, tri1 in enumerate(all_triangles):
        for v in range(u):
            tri2 = all_triangles[v]
            a, b, d = (f"sep{u}_{v}_{x}" for x in "abd")
            yield from declare(a, b, d)
            # Scale by a positive number until a coefficient is 1 or -1.
            yield (f"(assert (or (= {a} 1) (= {a} (- 1)) "
                   f"(= {b} 1) (= {b} (- 1))))")
            for tri, rel in [(tri1, ">="), (tri2, "<=")]:
                for x, y in tri:
                    yield f"(assert ({rel} (+ (* {a} {x}) (* {b} {y})) {d}))"

    yield "; Twice the polygon area is n*s. No uncovered open set remains."
    area = sum_terms([orient(*triangle(0, j)) for j in range(t)])
    yield f"(assert (= (* {k} {area}) (* {n} s)))"
    if left:
        raise ValueError(f"Unknown pins {sorted(left)!r}")
    yield "(check-sat)"
    if get_model:
        yield "(get-model)"
    yield "(exit)"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="number of polygon sides")
    parser.add_argument("k", type=int, help="number of congruent copies")
    parser.add_argument("t", type=int, help="maximum triangle count per copy")
    parser.add_argument("--pins", type=Path,
                        help="optional JSON with variable to rational equalities")
    parser.add_argument("--model", action="store_true", help="request a solver model")
    parser.add_argument("-o", "--output", type=Path)
    args = parser.parse_args()
    try:
        pins = None
        if args.pins:
            pins = json.loads(args.pins.read_text(encoding="utf-8"), parse_float=str)
            if not isinstance(pins, dict):
                raise ValueError("Pins must be a JSON object.")
        lines = generate(args.n, args.k, args.t, pins=pins, get_model=args.model)
        if args.output:
            with args.output.open("w", encoding="utf-8") as dst:
                for line in lines:
                    print(line, file=dst)
        else:
            for line in lines:
                print(line)
    except (TypeError, ValueError, OSError, ZeroDivisionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
