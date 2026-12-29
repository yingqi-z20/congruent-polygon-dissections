"""Integer replay for 单角远位移.md. No SAT library, geometry in sector.py."""

import json
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path

from check_large import scanY
from sector import Proof, at, need, parts, roots

grids = [(5, 8), (8, 13), (12, 18), (16, 23), (20, 28)]
counts = Counter()


def initial():
    for sg in (1, -1):
        for b, t in scanY(Fraction(2, 5), Fraction(1, 2), sg, 3):
            need(
                abs((t - sg * b) % 1 - Fraction(1, 2)) < 2 * b - Fraction(3, 4),
                sg,
                b,
                t,
            )


class Board:
    def __init__(self, m, n, y):
        self.cnf = []
        self.units = defaultdict(list)
        ids = {}

        def var(e, i, j, k):
            return ids.setdefault((e, i, j, k), len(ids) + 1)

        for e in (0,) if y else (1, -1):
            self.cnf.append([var(e, 0, 0, 2 if y else 0)])
            for i, j in product(range(-m, m + 1), range(-n, n + 1)):
                z = var(e, i, j, 2)
                for row in (
                    [(i - 1, j - 1, 0), (i, j, 0), (i, j + 1, 1)],
                    [(i, j - 1, 0), (i, j, 1), (i + 1, j + 1, 1)],
                ):
                    xs = [var(e, *key) for key in row]
                    self.cnf.append(xs + [-z])
                    self.cnf.extend([[z, -v] for v in xs])
                    self.cnf.extend([[-v, -w] for v, w in combinations(xs, 2)])
        for (e, i, j, k), v in ids.items():
            if j == 0 and (i < 0 and y and k == 2 or not y and k == 0 and e * i < 0):
                self.cnf.append([-v])
            if y:
                self.units[j, k].append([-v])
            elif k < 2:
                self.units[j, k, e].append([-v])
            if e == 1 and k < 2:
                for a in (i, i + 1):
                    if a == i and not k and (i + j) % 6 == 0:
                        continue
                    w = ids.get((-1, a, j, k))
                    if w is not None:
                        self.units[j, k, 0].append([-v, -w])
        self.n = len(ids)

    def constraints(self, core):
        z = self.cnf.copy()
        for arg in core:
            need(arg in self.units, arg)
            z.extend(self.units[arg])
        return z

    def valid(self, core):
        # Check reverse unit propagation (RUP) for each added clause.
        # An empty final clause proves the board impossible.
        lemmas = json.loads(next(proofs))
        need(isinstance(lemmas, list) and lemmas and lemmas[-1] == [])
        cnf = self.constraints(core)
        occ = defaultdict(list)
        units = []

        def record(c):
            if len(c) == 1:
                units.extend(c)
            for x in c:
                occ[x].append(c)

        for c in cnf:
            record(c)

        def conflict(cl):
            queue = units + [-x for x in cl]
            true = set()
            while queue:
                x = queue.pop()
                if x in true:
                    continue
                if -x in true:
                    return True
                true.add(x)
                for c in occ[-x]:
                    last = None
                    for y in c:
                        if y in true:
                            break
                        if -y not in true:
                            if last is not None:
                                break
                            last = y
                    else:
                        if last is None:
                            return True
                        queue.append(last)
            return False

        for clause in lemmas:
            need(
                isinstance(clause, list)
                and all(type(x) is int and 1 <= abs(x) <= self.n for x in clause)
            )
            need(conflict(clause), "RUP failed", core, clause)
            counts["RUP"] += 1
            if not clause:
                break
            record(clause)


@lru_cache(None)
def board(n, y):
    return Board(*grids[n], y)


@lru_cache(None)
def check(n, y, core):
    counts["unique_y" if y else "unique_x"] += 1
    board(n, y).valid(core)


def integers(w, d):
    need(isinstance(w, list) and len(w) == d and all(type(x) is int for x in w), w)
    return tuple(w)


class Replay(Proof):
    def __init__(self, flags, poly, n, items):
        super().__init__(flags, poly)
        self.n = n
        self.items = items[::-1]

    def test_y(self, m):
        if not self.items or self.items[-1][0] != "y":
            return
        _, phi, raw = self.items.pop()
        phi = integers(phi, 3)
        core = tuple(integers(q, 2) for q in raw)
        self.apply_y(phi, core)
        check(self.n, True, core)
        counts["y"] += 1
        return phi

    def test_x(self, m, u):
        kind, raw = self.items.pop()
        need(kind == "x")
        core = tuple(integers(q, 3) for q in raw)
        check(self.n, False, core)
        counts["x"] += 1
        return core


def readtree(data, flags, poly):
    n, raw = json.loads(next(data))
    need(type(n) is int)
    if n == -1:
        w = integers(raw, 3)
        need(min(at(w, q) for q in poly) < 0 < max(at(w, q) for q in poly))
        counts["lines"] += 1
        for child in parts(poly, w):
            need(child)
            readtree(data, flags, child)
    else:
        need(0 <= n < len(grids))
        z = Replay(flags, poly, n, raw)
        need(z.run() and not z.items and not list(z.failed()), flags, poly)
        counts["regions"] += 1
        counts["grid" + str(n)] += 1


if __name__ == "__main__":
    initial()
    stream = iter(sys.stdin)
    proofs = iter(Path(sys.argv[1]).read_text(encoding="utf8").splitlines())
    for flags, poly in roots():
        readtree(stream, flags, poly)
        counts["roots"] += 1
    need(next(stream, None) is None and next(proofs, None) is None)
    for k, v in sorted(counts.items()):
        print(k, v)
    print("OK")
