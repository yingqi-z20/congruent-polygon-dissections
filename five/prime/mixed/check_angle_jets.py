"""Alternate SymPy expression expansion and FLINT integer matrix check.

The only input from angle_jets.py is the list of cases and degree bounds.
"""

from collections import Counter, defaultdict
from functools import cache
from math import gcd
from pathlib import Path

import sympy as sp
from flint import fmpz_mat

DATA = Path(__file__).resolve().parents[3] / "复核记录/素数边/角差直线.txt"
u, v, w, a, ell, k = sp.symbols("u v w a l k")
x = [u, v, w]
m, n = ell - a, ell - a + 1
U = u + v - w
V = 1 / u + 1 / v - 1 / w
D = 1 + v / u + u / v + U + V


def require(ok):
    if not ok:
        raise ArithmeticError("alternate check failed")


def rate(f):
    return sum(b * t * sp.diff(f, t) for b, t in zip((m, n, ell), x))


def collect(f):
    result = defaultdict(int)
    for term in sp.Add.make_args(sp.expand(f)):
        degrees = tuple(int(term.as_powers_dict()[variable]) for variable in x)
        z = term
        for variable, degree in zip(x, degrees):
            z /= variable**degree
        result[degrees] += z
    return {key: val.expand() for key, val in result.items() if val != 0}


@cache
def start(sign):
    # Expand the coefficient of t^2 after replacing the two shifted
    # determinants by their differences from D. rho has arbitrary slope.
    t = sp.Symbol("t")
    slope = sp.Symbol("b")
    h = rate(D)
    h2 = rate(h)
    p = U + sign * V
    rhs = -(U + V) * h**2
    for s in (-1, 1):
        factor = (
            (p + s * slope * V * t)
            * (p + s * (rate(p) - slope * V) * t)
            * (-s * h * t + h2 * t**2 / 2)
        )
        rhs -= factor.expand().coeff(t, 2)
    require(not rhs.expand().has(slope))
    return collect(rhs)


DD = collect(D)


def derivative(poly, i, j):
    out = defaultdict(int)
    for (a0, b0, c0), value in poly.items():
        for (r, s, t), f in DD.items():
            multiplier = (
                (a0 * j - b0 * i) * t + (b0 * k - c0 * j) * r + (c0 * i - a0 * k) * s
            )
            out[a0 + r, b0 + s, c0 + t] += multiplier * f * value
    return {key: val.expand() for key, val in out.items() if val != 0}


def conditions(data, i, j, b):
    # Reduction by w^2+w+1 with rational polynomial arithmetic.
    for section, d, f in (("s", i + j, j), ("j", j, i), ("i", i, j)):
        if d == 0:
            continue
        rem = 0
        for (p, q, r), val in data.items():
            if section == "s":
                exp, neg = p + q, q
            elif section == "j":
                exp, neg = q, p
            else:
                exp, neg = p, q
            quotient, rest = divmod(exp, abs(d))
            exponent = (r - quotient * (1 if d > 0 else -1) * b) % 3
            rem += val * u**rest * w**exponent * (-1 if (quotient * f + neg) % 2 else 1)
        expr = sp.Poly(sp.rem(rem, w**2 + w + 1, w), u, w)
        for coeff in expr.coeffs():
            if coeff != 0:
                yield sp.Poly(coeff, a, ell, k, domain=sp.ZZ).as_dict()


@cache
def monomials(d, include_k):
    return sorted(
        [
            (i, j, r)
            for i in range(d + 1)
            for j in range(d + 1 - i)
            for r in range(d + 1 - i - j if include_k else 1)
        ],
        key=lambda item: (sum(item), item),
        reverse=True,
    )


def multiple(polys, degree, target):
    include_k = any(c for f in polys for _, _, c in f)
    mons = monomials(degree, include_k)
    col = {mon: i for i, mon in enumerate(mons)}
    require(all(key in col for key in target))
    rows = []
    for poly in polys:
        for p, q, r in monomials(degree - max(map(sum, poly)), include_k):
            values = [0] * len(mons)
            for (i, j, s), coeff in poly.items():
                values[col[i + p, j + q, s + r]] = int(coeff)
            rows.append(values)
    hnf = fmpz_mat(rows).hnf()
    z = [target.get(mon, 0) for mon in mons]
    val = 1
    for i in range(min(hnf.ncols(), hnf.nrows())):
        row = [int(hnf[i, j]) for j in range(len(z))]
        h = next((j for j, c in enumerate(row) if c), None)
        if h is None:
            break
        if not z[h]:
            continue
        d = gcd(row[h], z[h])
        val *= row[h] // d
        z = [(row[h] * q - z[h] * p) // d for p, q in zip(row, z)]
    require(not any(z))
    for p in [2, 3, 5, 7]:
        while val % p == 0:
            val //= p
    require(val == 1)
    return len(rows)


def check_section_one():
    # w=1: remove the monic-unit denominator of the remainder in v.
    den = (u * v * D.subs(w, 1)).expand()
    require(
        sp.factor(sp.discriminant(den, v) - (u**2 - 7 * u + 1) * (u**2 + u + 1)) == 0
    )
    for sign in (-1, 1):
        expr = sum(val * u**p * v**q for (p, q, _), val in start(sign).items())
        expr = (expr * u**3 * v**3).expand()
        rr = sp.cancel(sp.rem(expr, den, v))
        num, divisor = rr.as_numer_denom()
        require(sp.Poly(divisor, u).LC() in [1, -1])
        require(sp.Poly(num, u, v).LC() == (1 if sign == 1 else 5))
        print(
            "w=1",
            sign,
            "leading",
            sp.Poly(num, u, v).LC(),
            "denominator",
            sp.factor(divisor),
        )


def main():
    check_section_one()
    todo = {
        (i, j, b, sign)
        for i in range(1, 9)
        for j in range(-i, i + 1)
        for b in range(3)
        for sign in (-1, 1)
        if abs(i + j) <= 4
        and gcd(gcd(i, j), gcd(3, b)) == 1
        and not (i == -j and b == 2)
    }
    totals = Counter()
    for line in DATA.read_text().splitlines():
        if not line[0].isdigit():
            continue
        i, j, b, sign, steps, degree, _ = map(int, line.split())
        todo.remove((i, j, b, sign))
        require(steps in (0, 2) and degree <= 6)
        polys = []
        section = start(sign)
        for order in range(steps + 1):
            for eq in conditions(section, i, j, b):
                if eq not in polys:
                    polys.append(eq)
            if order < steps:
                section = derivative(section, i, j)
        target = {(0, 0, 0): 1}
        if (i, j, b, sign) == (1, -1, 1, 1):
            target = {(1, 0, 1): 1, (0, 0, 1): 1}
        elif sign == 1 and (i, j) == (1, 0) and b:
            target = {(0, 0, 1): 1}
        totals[steps, degree] += 1
        multiple(polys, degree, target)
    require(not todo and sum(totals.values()) == 204)
    print("HNF checks", sum(totals.values()), sorted(totals.items()))


if __name__ == "__main__":
    main()
