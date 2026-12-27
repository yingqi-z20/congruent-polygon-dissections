#!/usr/bin/env python3
"""Generate finite local SAT checks from the endpoint proof in the cross model.

The default output is SMT-LIB. With --z3 PATH, run both the positive and
negative controls. The proof for arbitrary rank is in the accompanying text.
"""
from __future__ import annotations

from argparse import ArgumentParser
from itertools import combinations
from subprocess import run


def ball(n, radius):
    if n == 0:
        yield ()
        return
    for i in range(-radius, radius+1):
        for rest in ball(n-1, radius-abs(i)):
            yield i, *rest


def neighbor(p, i, sign):
    return p[:i]+(p[i]+sign,)+p[i+1:]


def formula(d=2, mode="horizontal", radius=3):
    if d < 1 or radius < 1 or mode not in ("horizontal", "diagonal", "line"):
        raise ValueError("Invalid test")
    points = list(ball(d+1, radius))
    indices = {p: i for i, p in enumerate(ball(d+1, radius+1))}
    clauses = []
    used = set()

    def variable(p, side, name):
        v = f"{name}{side}_{indices[p]}"
        used.add(v)
        return v

    def same(p, name):
        clauses.append(f"(= {variable(p, 0, name)} {variable(p, 1, name)})")

    def exact(target, options):
        clauses.append(f"(= {target} (or {' '.join(options)}))")
        for a, b in combinations(options, 2):
            clauses.append(f"(not (and {a} {b}))")

    for p in points:
        z, x = p[:2]
        for side in [0, 1]:
            L = [variable(neighbor(p, j, sign), side, "h")
                 for j in range(1, d+1) for sign in (1, -1)]
            L += [variable(neighbor(p, 0, 1), side, "f"),
                  variable(neighbor(p, 0, -1), side, "g")]
            exact(variable(p, side, "p"), L)
        if ((mode == "horizontal" and x >= 0)
                or (mode == "line" and x != 0)
                or (mode == "diagonal" and x+z >= 0)):
            same(p, "p")

    for p in indices:
        z, x = p[:2]
        for side in [0, 1]:
            exact(variable(p, side, "h"),
                  [variable(p, side, c) for c in ("f", "g")])
        # Maximal change of h. Equality for g above follows from the
        # vertical recurrence and finite support, before applying SAT.
        if mode == "diagonal":
            fixed = x+z > 0 or (x+z == 0 and x > 0)
            stable = x+z > 0
        else:
            outer = (x > 0 if mode == "horizontal" else x != 0)
            fixed = outer or (x == 0 and z > 0)
            stable = outer and z > 0
        if fixed:
            same(p, "h")
        if stable:
            same(p, "g")
    origin = (0,)*(d+1)
    clauses.append(variable(origin, 0, "h"))
    clauses.append("(not "+variable(origin, 1, "h")+")")
    yield "(set-logic QF_UF)"
    for v in sorted(used):
        yield f"(declare-const {v} Bool)"
    for c in clauses:
        yield f"(assert {c})"
    yield "(check-sat)"


def check(z3):
    count = 0
    for mode in ("horizontal", "diagonal", "line"):
        for d in range(1, 6):
            want = "sat" if d == 1 and mode != "line" else "unsat"
            data = "\n".join(formula(d, mode))+"\n"
            command = run([z3, "-in"], text=True, input=data,
                          capture_output=True, timeout=30, check=True)
            if command.stdout.strip() != want:
                raise AssertionError((mode, d, want, command.stdout, command.stderr))
            count += 1
    return count


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--z3")
    cli.add_argument("--mode", default="horizontal")
    cli.add_argument("--arms", type=int, default=2)
    args = cli.parse_args()
    if args.z3:
        print("Local endpoint checks passed:", check(args.z3))
    else:
        print(*formula(args.arms, args.mode), sep="\n")
