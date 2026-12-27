#!/usr/bin/env python3
"""Reproducible cross-checks. No third-party Python dependencies.

Run python3 verify.py --z3 /path/to/z3 for extra end-to-end SMT-LIB tests.
"""
from __future__ import annotations

import argparse
from collections.abc import Iterable
from fractions import Fraction
from functools import cache
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from bounded import generate, number
from check_three import check as check_three
from check_four import check as check_four
from check_five import check as check_five
from check_generic import check as check_generic
from check_scissors import check as check_scissors
from check_window import check as check_window
from check_wiring import check as check_wiring
from check_square import check as check_square
from check_layers import check as check_layers
from check_cross import check as check_cross

Pair = tuple[tuple[int, ...], tuple[int, ...]]


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def direct(n: int) -> set[Pair]:
    """Enumerate A+B=[0,n) via the least uncovered cell, without radix rules."""
    result = set()
    target = (1 << n)-1

    def extend(a: tuple, b: tuple, used: int) -> None:
        if used == target:
            result.add((a, b))
            return
        mask = target ^ used
        first = (mask & -mask).bit_length()-1
        # A new number below first would give an immediate collision with 0.
        # A sum of two positive new/old entries cannot first cover this cell.
        for to_a in (True, False):
            other = b if to_a else a
            block = sum(1 << (first+y) for y in other)
            if block > target or used & block:
                continue
            if to_a:
                extend(a+(first,), b, used | block)
            else:
                extend(a, b+(first,), used | block)

    extend((0,), (0,), 1)
    return result


@cache
def mixed(n: int) -> frozenset[Pair]:
    """Each radix is assigned to A or B. No covering tests in this recursion."""
    if n == 1:
        return frozenset({((0,), (0,))})
    result = set()
    for q in range(2, n+1):
        if n % q:
            continue
        step = n // q
        for a, b in mixed(step):
            result.add((tuple(i*step+x for i in range(q) for x in a), b))
            result.add((a, tuple(i*step+x for i in range(q) for x in b)))
    return frozenset(result)


def pin_triangles(vertices: Iterable) -> dict:
    out = {}
    for j, tri in enumerate(vertices):
        for a, (x, y) in enumerate(tri):
            out[f"p0_{j}_{a}x"] = x
            out[f"p0_{j}_{a}y"] = y
    return out


def pin_translations(points: Iterable) -> dict:
    out = {}
    for i, (x, y) in enumerate(points, start=1):
        out.update({f"a{i}":1, f"b{i}":0, f"d{i}":0,
                    f"e{i}":1, f"t{i}":x, f"u{i}":y})
    return out


def strips(n: int, a: tuple, b: tuple) -> dict:
    """Rational placements realizing a discrete factorization in a diamond."""
    def vertex(j, v):
        u = Fraction(j, n)
        return (u-v, u+v-1)
    tri = []
    for j in b:
        p, q, r, s = (vertex(j, 0), vertex(j+1, 0),
                      vertex(j+1, 1), vertex(j, 1))
        tri.extend([(p, q, r), (p, r, s)])
    pins = pin_triangles(tri)
    pins.update(pin_translations((Fraction(x, n), Fraction(x, n)) for x in a[1:]))
    return pins


def cases():
    yield "triangle", (3, 1, 1), None, "sat"
    yield "square-too-small", (4, 1, 1), None, "unsat"
    yield "square-one-copy", (4, 1, 2), None, "sat"
    yield "square-halves", (4, 2, 1), None, "sat"
    yield "square-thirds-angle", (4, 3, 1), None, "unsat"
    yield "hexagon-four-angle", (6, 4, 1), None, "unsat"
    yield "pentagon-three-angle", (5, 3, 1), None, "unsat"
    p = pin_triangles([((1, 0), (0, 1), (-1, 0))])
    for d, e, label, want in [(1, -1, "mirror", "sat"),
                              (-1, -1, "half-turn", "sat"),
                              (1, 1, "coincident", "unsat"),
                              (-1, 1, "mirror-overlap", "unsat")]:
        mat = {"a1":d, "b1":0, "d1":0, "e1":e, "t1":0, "u1":0}
        yield label, (4, 2, 1), {**p, **mat}, want
    for n, a, b in [(3, (0, 1, 2), (0,)), (4, (0, 1), (0, 2)),
                    (8, (0, 1, 4, 5), (0, 2))]:
        params = (4, len(a), 2*len(b))
        pins = strips(n, a, b)
        yield f"strips-{n}", params, pins, "sat"
        move = {"t1":pins["t1"]/2, "u1":pins["u1"]/2}
        yield f"overlap-{n}", params, {**pins, **move}, "unsat"
    # A fixed motion sends two different prototype triangles together.
    # Per-triangle rotations could match; one common map cannot.
    bad = strips(2, (0, 1), (0,))
    bad.update({"p1_1_0x":1, "p1_1_0y":0})
    yield "common-motion", (4, 2, 2), bad, "unsat"


def run_solver_tests(solver: str):
    count = 0
    for label, params, pins, expected in cases():
        source = "\n".join(generate(*params, pins=pins)) + "\n"
        proc = subprocess.run([solver, "-in"], input=source, text=True,
                              capture_output=True, timeout=25)
        check(proc.returncode == 0 and proc.stdout.strip() == expected,
              (label, expected, proc.stdout, proc.stderr))
        print(f"{label:<25} {expected}", flush=True)
        count += 1
    print("Solver checks passed", count)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--z3", help="path to a Z3 executable")
    cli.add_argument("--cxx", help="C++17 compiler with __int128 for the five-copy cover")
    cli.add_argument("--max-grid", type=int, default=96)
    args = cli.parse_args()
    check_three()
    print("Exact three-term determinants passed.")
    print("Four-copy identities and arithmetic passed:", check_four())
    print("Five-copy rank certificates passed:", check_five())
    print("Large integer criterion:", check_generic())
    print("Piecewise translation tests:", check_scissors())
    print("Window circulation tests:", check_window())
    if args.cxx:
        folder = Path(__file__).resolve().parent
        with TemporaryDirectory(prefix="polygon-cover-") as job:
            exe = Path(job) / "check_vertices"
            subprocess.run([args.cxx, "-std=c++17", "-O3", "-Wall", "-Wextra",
                            str(folder / "check_vertices.cpp"), "-o", str(exe)],
                           check=True)
            subprocess.run([str(exe), str(folder / "vertex_cells.txt")], check=True)
    else:
        print("Skipped the five-copy cover. Pass --cxx to verify it.", file=sys.stderr)
    for label, value in check_wiring().items():
        print(label, value)
    check_square()
    print("Two-row panels verified:", check_layers())
    total = 0
    for n in range(1, args.max_grid+1):
        left = direct(n)
        right = mixed(n)
        check(left == right, (n, left ^ right))
        total += len(left)
    print(f"Ordered direct sums checked up to N={args.max_grid}: {total}")
    check(number("-7/2") == "(- (/ 7 2))", "SMT rational")
    check(number(0) == "0", "SMT zero")
    for bad in [(2, 1, 1), (3, 0, 1), (3, 2, 0)]:
        try:
            list(generate(*bad))
        except ValueError:
            continue
        raise AssertionError(bad)
    try:
        list(generate(4, 2, 1, pins={"typo":1}))
    except ValueError:
        pass
    else:
        raise AssertionError("Unknown pins must be rejected.")
    for label, params, pins, _ in cases():
        source = "\n".join(generate(*params, pins=pins))
        check("(check-sat)" in source and source.count("(") == source.count(")"),
              label)
    print("Generator checks passed.")
    if args.z3:
        run_solver_tests(args.z3)
        print("Local endpoint checks passed:", check_cross(args.z3))
    else:
        print("Skipped solver calls. Pass --z3 to include them.", file=sys.stderr)


if __name__ == "__main__":
    main()
