"""Independent polynomial-action and Sylvester checks for 分母的奇数阶.md.

Only the standard library is needed. Input consists of the four proposed
moment polynomials, three elimination polynomials and two constants.
"""

import re
from fractions import Fraction
from itertools import pairwise
from math import comb, gcd, lcm
from pathlib import Path

N = 9
CHOOSE = [[comb(i, j) for j in range(i + 1)] for i in range(2 * N + 1)]
LCM = lcm(*range(1, N + 1))
DATA = Path(__file__).resolve().parents[3] / "复核记录/素数边/奇数阶.txt"


def require(ok):
    if not ok:
        raise ArithmeticError("trace cross-check failed")


def parse(expr):
    out = {}
    for sign, term in re.findall(
        r"([+-])([^+-]+)", "+" + expr.replace(" ", "").lstrip("+")
    ):
        coeff = Fraction(sign + "1")
        deg = [0, 0]
        for token in term.split("*"):
            if token[0] in "qg":
                idx = "qg".index(token[0])
                deg[idx] += 1 if len(token) == 1 else int(token[2:])
            else:
                coeff *= Fraction(token)
        require(tuple(deg) not in out and 10**200 % coeff.denominator == 0)
        out[tuple(deg)] = coeff
    return out


def moments(q, g, k):
    # V[d] is 5 * 10^d * the d-th moment of the convolution.
    a = [
        (10 * (g - q) - 5) ** j + (10 * (g - q) + 5) ** j - (10 * (g - 2 * q)) ** j
        for j in range(N + 1)
    ]
    v = []
    for j in range(N + 1):
        v.append(
            a[j]
            - sum(
                CHOOSE[j][d] * (2 * (10**d + a[d]) // 5) * v[j - d]
                for d in range(2, j + 1, 2)
            )
        )

    # Take coefficients of (10 j)^b when applying the logarithm to (10 j)^b.
    # Differences in b recover the value of the twisted trace.
    diagonal = [[0] * (N + 1) for _ in range(N + 1)]
    powers = [(10 * k) ** j for j in range(N + 1)]
    multiplication = [
        [CHOOSE[d][i] * powers[d - i] for i in range(d + 1)] for d in range(N + 1)
    ]
    for b in range(N + 1):
        # A derivative of order d costs 10^d, each new factor costs 5.
        poly = [[0] * (2 * N + 1) for _ in range(N + 1)]
        poly[0][b] = 1
        for length in range(1, N + 1):
            nxt = [[0] * (2 * N + 1) for _ in range(N + 1)]
            for e in range(length - 1, N):
                for t in range(max(0, b + e - N), b + e + 1):
                    y = poly[e][t]
                    if not y:
                        continue
                    for u in range(min(t, t + N - e - b) + 1):
                        base = 2 * y * CHOOSE[t][u] * v[u] * (-1) ** u
                        if not base:
                            continue
                        # The two reflected terms cancel unless i and u have the same parity.
                        for d in range(1, N - e + 1):
                            z = CHOOSE[e + d][d] * base
                            for i in range(u % 2, d + 1, 2):
                                power = t - u + i
                                if power >= b + e + d - N:
                                    nxt[e + d][power] += z * multiplication[d][i]
            poly = nxt
            mult = (-1) ** (length - 1) * (LCM // length) * 5 ** (N - length)
            for d in range(3, N + 1, 2):
                diagonal[d][b] += mult * poly[d][b]
    out = {}
    for d in range(3, N + 1, 2):
        vals = diagonal[d][: d + 1]
        total = 0
        for r in range(d + 1):
            total += vals[0] * 2 ** (d - r) * (-1) ** r
            vals = [y - x for x, y in pairwise(vals)]
        out[d] = Fraction(total, 20**d * LCM * 5**N)
    return out


def resultant(a, b):
    # Descending degree order, retain zero leading coefficients.
    da, db = len(a) - 1, len(b) - 1
    size = da + db
    den = lcm(*(x.denominator for x in a + b))
    mat = []
    for poly, count in ((a, db), (b, da)):
        block = [int(x * den) for x in poly]
        for j in range(count):
            mat.append([0] * j + block + [0] * (count - 1 - j))
    scale = sign = 1
    for i in range(size - 1):
        pivot = next((j for j in range(i, size) if mat[j][i]), None)
        if pivot is None:
            return Fraction(0)
        if i != pivot:
            mat[i], mat[pivot] = mat[pivot], mat[i]
            sign = -sign
        top = mat[i]
        for row in mat[i + 1 :]:
            for j in range(i + 1, size):
                num = top[i] * row[j] - row[i] * top[j]
                row[j], rem = divmod(num, scale)
                require(rem == 0)
        scale = top[i]
    return Fraction(sign * mat[-1][-1], den**size)


def evaluate(f, q, g):
    return sum(c * q**i * g**j for (i, j), c in f.items())


def main():
    data = DATA.read_text().splitlines()
    polys = {}
    for line in data[:7]:
        kind, d, expr = line.split(" ", 2)
        polys[kind, int(d)] = parse(expr)
    fs = {d: polys["F", d] for d in (3, 5, 7, 9)}
    rs = {d: polys["R", d] for d in (5, 7, 9)}
    for d, f in fs.items():
        require(max(i + j for i, j in f) == d)
    count = 0
    for k in range(N + 1):
        for g in range(N + 1 - k):
            for q in range(N + 1 - k - g):
                for d, value in moments(q, g, k).items():
                    require(value == evaluate(fs[d], q, g + 2 * k))
                count += 1
    print("trace grid", count, "moments", 4 * count)
    for d, r in rs.items():
        require(all(j == 0 for i, j in r))
        require(max(i for i, j in r) == 3 * d - 5)
        # Total degree of the resultant is at most 3*d.
        for q in range(3 * d + 1):

            def coeffs(h, q=q):
                a = [Fraction(0)] * (h + 1)
                for (i, j), coeff in fs[h].items():
                    a[h - j] += coeff * q**i
                return a

            require(
                resultant(coeffs(3), coeffs(d))
                == q * (4 * q**2 - 1) ** 2 * evaluate(r, q, 0)
            )
        print("first elimination", d, "values", 3 * d + 1)

    def final(h):
        return [rs[h].get((i, 0), Fraction(0)) for i in range(3 * h - 5, -1, -1)]

    nums = []
    for d, row in zip((7, 9), data[7:9]):
        f = resultant(final(5), final(d))
        require(f == Fraction(row.split()[-1]))
        nums.append(f.numerator)
    require(gcd(*nums) == 3**184)
    print("second elimination gcd = 3^184")


if __name__ == "__main__":
    main()
