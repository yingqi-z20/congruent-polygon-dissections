#!/usr/bin/env python3
"""Finite exact checks for the trimer reduction and the five-direction layout.

Only the Python standard library is needed. This verifies test instances,
not the universal-machine construction or its asymptotic existence proof.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import isqrt
from random import Random
from typing import NamedTuple


def require(value, context):
    if not value:
        raise AssertionError(context)


def check_bits():
    cases = 0
    for r in range(1, 8):
        # The 3r copies are determined by the a_i variables.
        for a in product(range(2), repeat=r):
            b = {(i, c): 1-a[i] for i in range(r) for c in range(3)}
            d = defaultdict(set)
            for (i, c), val in b.items():
                d[(i+(c == 0)) % r].add(1-val)
            agrees = all(len(values) == 1 for values in d.values())
            require(agrees == (len(set(a)) == 1), (r, a))
            cases += 1
        for label in ("a", "d"):
            colors = defaultdict(list)
            for i in range(r):
                for c in range(3):
                    index = i if label == "a" else (i+(c == 0)) % r
                    colors[index].append((c+(1 if label == "a" else 2)) % 3)
            for used in colors.values():
                require(sorted(used) == [0, 1, 2], (label, used))
    for r in range(1, 9):
        for b in product(range(2), repeat=r):
            # Count witnesses for a forbidden complete pattern b=(1,...,1).
            count = sum(all(v+(i == j) <= 1 for i, v in enumerate(b))
                        for j in range(r))
            require(bool(count) == (not all(b)), (r, b))
            cases += 1
    for a, b, c, rhs in product(range(2), repeat=4):
        sols = [(u, v) for u, v in product(range(2), repeat=2)
                if a+b+u == 1 and u+v == 1 and v+c == rhs]
        require(len(sols) == (a+b+c == rhs), (a, b, c, rhs))
        cases += 1
    return cases


def check_wire_lengths():
    cases = 0
    for length in range(3, 61, 3):
        choices = Counter()
        for left, right in product(range(2), repeat=2):
            cells = list(range(1-left, length+right))
            # Independently fill the least uncovered point first.
            while len(cells) >= 3 and cells[2] == cells[0]+2:
                cells = cells[3:]
            if not cells:
                choices[left, right] += 1
        require(choices == Counter({(1, 0):1, (0, 1):1}), choices)
        cases += 1
    for k in range(1, 11):
        choices = Counter()
        for ends in product([(1, 0), (0, 1)], repeat=k):
            if all(ends[j][1]+ends[j+1][0] == 1 for j in range(k-1)):
                choices[ends[0][0], ends[-1][1]] += 1
        require(choices == Counter({(1, 0):1, (0, 1):1}), choices)
        cases += 1
    return cases


def check_bends():
    cases = 0
    variants = [(a, 0, 2+(a-2+2) % 3, 2+(a-2+1) % 3)
                for a in (2, 3, 4)]
    for line in variants:
        require(set(line) == {0, 2, 3, 4}, line)
        directions = line*2
        for i, j in combinations(range(8), 2):
            if not 2 <= j-i <= 6:
                continue
            coeff = Counter()
            for l in range(i, j):
                coeff[directions[l]] += 1 if l < 4 else -1
            witness = directions[i+{2:1, 3:1, 4:1, 5:2, 6:3}[j-i]]
            require(witness not in {directions[i], directions[j]}
                    and abs(coeff[witness]) == 1, (directions, i, j))
            cases += 1
    for i, j in product(variants, repeat=2):
        for left, right in [(i, j), (i[::-1], j[::-1])]:
            require(left[0] != right[1] or right[0] != left[1], (left, right))
            cases += 1
    return cases


def check_patches():
    # One 3 by 6 column block. At each row either any nonempty subset
    # of its three cells is a hole start, or the row is unused.
    totals = 0
    for mask in range(1 << 12):
        cells = [(i % 3, i//3) for i in range(12) if mask >> i & 1]
        if any(0 < abs(y-y2) <= 2 for (x, y), (x2, y2)
               in combinations(cells, 2)):
            continue
        patches = {y for x, y in cells}
        byrow = {y+j for y in patches for j in range(3)}
        selected = Counter((x, y) for y in range(6) if y not in byrow
                           for x in range(3))
        for y in patches:
            for x in range(3):
                if (x, y) not in cells:
                    selected.update((x, y+j) for j in range(3))
        holes = Counter((x, y+j) for x, y in cells for j in range(3))
        require(selected+holes == Counter(product(range(3), range(6))), mask)
        totals += 1
    return totals


# Exact algebra in Z[theta], theta^2 = 1-theta, 0 < theta < 1.
class Z5(NamedTuple):
    a: int
    b: int = 0

    def __add__(self, other):
        return Z5(self.a+other.a, self.b+other.b)

    def __neg__(self):
        return Z5(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if isinstance(other, int):
            return Z5(self.a*other, self.b*other)
        return Z5(self.a*other.a+self.b*other.b,
                  self.a*other.b+self.b*other.a-self.b*other.b)

    def floor(self):
        # sqrt(5*b*b) is irrational unless b=0.
        x = isqrt(5*self.b*self.b)
        return (2*self.a-self.b+(-x-1 if self.b < 0 else x))//2

    def invunit(self):
        norm = self.a*self.a-self.a*self.b-self.b*self.b
        require(abs(norm) == 1, self)
        return Z5(self.a-self.b, -self.b)*norm

    def clear(self, eps):
        frac = self - Z5(self.floor())
        return (frac-eps).floor() >= 0 and (ONE-frac-eps).floor() >= 0


ZERO, ONE, TH = Z5(0), Z5(1), Z5(0, 1)


# Four integer coordinates for a vector in the basis 1,U^2,U^3,U^4.
Z = (0, 0, 0, 0)
E, F, G, H = [tuple(int(i == j) for i in range(4)) for j in range(4)]
V = (-1, -1, -1, -1)
ROOTS = E, V, F, G, H
BASIS = 0, 2, 3, 4


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def scale(a, m):
    return tuple(x*m for x in a)


def sub(a, b):
    return add(a, scale(b, -1))


def rotate(a, h):
    out = Z
    for t, d in zip(a, BASIS):
        out = add(out, scale(ROOTS[(h+d) % 5], t))
    return out


def by_theta(a):
    return add(rotate(a, 1), rotate(a, -1))


def rhombus(p):
    # U^2=-1+theta U, U^3=-theta-theta U, U^4=theta-U.
    a, b, c, d = p
    return Z5(a-b, d-c), Z5(-d, b-c)


def det(a, b):
    x, y = rhombus(a)
    r, s = rhombus(b)
    return x*s-y*r


def check_trade():
    # (h,t) denotes the isometry z -> U^h z + t.
    def compose(f, g):
        h, t = f
        j, u = g
        return (h+j) % 5, add(t, rotate(u, h))

    motions = [(h, scale(ROOTS[h], a)) for h in range(5) for a in range(3)]
    plus = [(4, scale(ROOTS[4], a)) for a in range(3)]
    minus = [(0, scale(V, a)) for a in range(3)]
    images = [Counter(compose(g, t) for g in motions for t in tr)
              for tr in (plus, minus)]
    require(images[0] == images[1] and len(images[0]) == 45, images)
    for u in ROOTS:
        require(rotate(u, 5) == u, u)
        require(by_theta(by_theta(u)) == sub(u, by_theta(u)), u)
        x, y = rhombus(u)
        require(rhombus(by_theta(u)) == (x*TH, y*TH), u)
    for a, b in combinations(ROOTS, 2):
        det(a, b).invunit()
    require(rhombus(V) == (ZERO, ONE), "U")
    # The local exchanges connect all 15 placements.
    reached = {(0, 0)}
    for _ in range(5):
        reached |= {((h+1) % 5, b) for h, a in reached for b in range(3)}
    require(len(reached) == 15, reached)
    pts = [1000*(2**l) for l in range(1, 101)]
    distances = [y-x for x, y in combinations(pts, 2)]
    require(len(set(distances)) == len(distances), "marker distances")
    return len(images[0]), len(distances)


class Segment(NamedTuple):
    line: int
    idx: int
    var: int
    eq: int
    port: int
    base: tuple
    direc: int

    @property
    def near(self):
        return self.var if self.idx < 4 else self.eq

    @property
    def depth(self):
        return min(self.idx, 7-self.idx)


def make_layout(seed, m):
    """One variable connected to three equations, with 2+2+4 carry pieces.

    Segments may have millions of integer steps. We store entire segments
    symbolically and never rely on floating coordinates at a crossing.
    """
    rng = Random(seed)
    def rand4():
        return tuple(rng.randrange(1, 10**10) for _ in range(4))
    bases = [scale(rand4(), 3) for _ in range(4)]
    w = scale(E, 3)
    eps = Z5(3)
    for _ in range(m):
        w = by_theta(w)
        eps = eps*TH
    wy = sub(rotate(w, 1), rotate(w, -1))
    segments = []
    line = length = 0
    for c, (dx, dy) in enumerate([(1, 0), (0, 1), (1, 1)]):
        a = add(bases[0], scale(E, c))
        b = add(bases[c+1], scale(E, c))
        directions = (c+2, 0, 2+(c+2) % 3, 2+(c+1) % 3)
        for carry_x, carry_y in product(range(dx+1), range(dy+1)):
            delta = add(sub(scale(w, carry_x), scale(by_theta(w), dx)),
                        sub(scale(wy, carry_y), scale(by_theta(wy), dy)))
            end = add(b, delta)
            target = sub(end, a)
            require(all(val % 3 == 0 for val in target), target)
            first = scale(rand4(), 3)
            second = sub(target, first)
            here = a
            for idx, d in enumerate(directions*2):
                count = (first if idx < 4 else second)[BASIS.index(d)]
                require(count and count % 3 == 0, count)
                segments.append(Segment(line, idx, 0, c+1, c, here, d))
                here = add(here, scale(ROOTS[d], count))
                length += abs(count)
            require(here == end, (line, here, end))
            line += 1
    return segments, eps, length


def local(s, t):
    if s.line == t.line:
        return abs(s.idx-t.idx) == 1
    if s.near != t.near:
        return False
    return ((s.depth == t.depth == 0) or
            (s.port == t.port and s.depth+t.depth == 1))


def check_layout():
    forbidden = {Z}
    forbidden.update(scale(v, sign) for v in ROOTS for sign in (1, -1))
    forbidden.update(add(scale(E, i), scale(V, j))
                     for i in range(-2, 3) for j in (-2, -1, 1, 2))
    segments, width, length = make_layout(20261226, 40)
    # For the chosen coordinates the rectangle has |e,v|-coordinates <=
    # 3*width. A dual lattice functional has coefficients <= 1/theta.
    # A margin of 64*width dominates the perturbation of both rectangles.
    margin = width*64
    checked = near = 0
    for s, t in combinations(segments, 2):
        if local(s, t):
            near += 1
            continue
        d, d2 = ROOTS[s.direc], ROOTS[t.direc]
        companions = [d2] if d != d2 else [w for w in ROOTS if w != d]
        for f in forbidden:
            delta = sub(sub(s.base, t.base), f)
            for pair in companions:
                inv = det(d, pair).invunit()
                p = det(delta, pair)*inv
                q = det(d, delta)*inv
                if p.clear(margin) or q.clear(margin):
                    break
            else:
                raise AssertionError((s, t, f))
            checked += 1
    # Contact cases are handled in the proof by lattice independence.
    # Check the same absence of vertical offsets for short integer stubs.
    for d, d2 in combinations(ROOTS[2:], 2):
        for i, j, k in product(range(-2, 3), range(-6, 7), range(-6, 7)):
            vec = add(scale(E, i), add(scale(d, j), scale(d2, k)))
            if vec in forbidden:
                require(abs(i)+abs(j)+abs(k) <= 1, (i, j, k, vec))
    return len(segments), length, checked, near


def check():
    return {
        "Boolean reductions": check_bits(),
        "Straight wires and endpoint propagation": check_wire_lengths(),
        "Bend and color types": check_bends(),
        "Valid 3-by-6 repair patterns": check_patches(),
        "Exchange terms, dyadic distances": check_trade(),
        "Segments, steps, nonlocal tests, local pairs": check_layout(),
    }


if __name__ == "__main__":
    for name, value in check().items():
        print(name, value)
    print("Finite wiring checks passed.")
