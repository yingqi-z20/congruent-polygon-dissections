"""Exact folded determinant calculation in 分母的奇数阶.md (python-flint)."""

from functools import cache
from math import comb, gcd

from flint import fmpq, fmpq_mpoly_ctx

ring = fmpq_mpoly_ctx.get(["q", "g", "k"])
q, g, k = ring.gens()
one = q**0
zero = 0 * one


def require(condition):
    if not condition:
        raise ArithmeticError("identity failed")


@cache
def numerator(n):
    ell = g - 2 * q
    return (ell + q + fmpq(1, 2)) ** n + (ell + q - fmpq(1, 2)) ** n - ell**n


@cache
def denominator(n):
    return zero if n % 2 else 2 + int(n == 0) + 2 * numerator(n)


@cache
def value(n):
    # n-th derivative at 0 of a(x)/(1 + 2 cosh(x) + a(x) + a(-x)).
    return (
        numerator(n)
        - sum(comb(n, i) * denominator(i) * value(n - i) for i in range(2, n + 1, 2))
    ) / 5


@cache
def weight(w, step, n):
    if not step:
        return -(1 + (-1) ** n) * fmpq(w, 2) ** n * value(n)
    return sum(
        comb(n, j) * k ** (n - j) * fmpq(step * w, 2) ** j * value(j)
        for j in range(n + 1)
    )


def moments(bound):
    # For each prescribed total step count, accumulate the two signed
    # displacements and the zero step, retaining all derivatives through bound.
    result = [zero] * (bound + 1)
    for total in range(-bound, bound + 1):
        table = {0: [one] + [zero] * bound}
        for length in range(1, bound + 1):
            nxt = {}
            for before, row in table.items():
                for step in (-1, 0, 1):
                    pos = before + step
                    if abs(total - pos) > bound - length:
                        continue
                    if pos not in nxt:
                        nxt[pos] = [zero] * (bound + 1)
                    for d in range(bound + 1):
                        nxt[pos][d] += sum(
                            comb(d, j) * row[d - j] * weight(2 * pos - total, step, j)
                            for j in range(d + 1)
                        )
            table = nxt
            if total in table:
                for d in range(bound + 1):
                    z = table[total][d]
                    if d < length:
                        # Lower derivatives may cancel only after summing over total.
                        continue
                    result[d] += fmpq((-1) ** (length + 1), length) * z
    return result


def main():
    output = moments(9)
    fs = []
    for j in (3, 5, 7, 9):
        poly = output[j]
        require(poly.derivative(2) == 2 * poly.derivative(1))
        require(poly.total_degree() == j)
        f = poly.subs({2: 0})
        require(all(10**50 % x.denominator == 0 for x in f.coeffs()))
        print("F", j, f)
        fs.append(f)
    exceptional = q * (4 * q**2 - 1) ** 2
    polys = []
    for j, f in zip((5, 7, 9), fs[1:]):
        res = fs[0].resultant(f, 1)
        a, b = divmod(res, exceptional)
        require(not b)
        require(a.degrees()[1:] == (0, 0))
        require(a.total_degree() == 3 * j - 5)
        require(all(10**200 % x.denominator == 0 for x in a.coeffs()))
        print("R", j, a)
        polys.append(a)
    values = []
    for j, f in zip((7, 9), polys[1:]):
        res = polys[0].resultant(f, 0)
        require(res.is_constant())
        c = res(0, 0, 0)
        require(c and 10**10000 % c.denominator == 0)
        values.append(int(c.numerator))
        print("resultant 5", j, c)
    common = gcd(*values)
    require(common == 3**184)
    print("gcd", common, "= 3^184")


if __name__ == "__main__":
    main()
