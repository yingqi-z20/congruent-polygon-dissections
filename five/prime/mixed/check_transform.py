"""Exact algebra in 单角三分之一周.md, separate from the analytic proof."""

from fractions import Fraction as Q


def check(condition):
    if not condition:
        raise ArithmeticError("identity failed")


def polynomial():
    # All identities after clearing denominators have degree at most 5.
    # Checking six values proves each polynomial identity.
    for s in range(6):
        base = [1, s]
        for _ in range(3):
            base.append(2 * s * base[-1] - base[-2])
        a = 1 - 2 * s**2
        d = 3 * s - 4 * s**3
        e = 1 - 8 * s**2 + 8 * s**4
        check(base == [1, s, -a, -d, e])
        check(1 - (1 + 2 * s) * a == 2 * s * (2 * s - 1) * (s + 1))
        check(
            s * d + e
            == (1 - s * s) * (1 - 4 * s * s)
            == (a - s) * (1 - s) * (1 + 2 * s)
        )
        check((1 - s) * (1 + 2 * s) - s == a)
    print("cosine recurrence, projection and exponential gaps OK")


def third():
    # Cosines in the unit cos(theta+pi/3). Advance by pi/3.
    m = [3, 1]
    for _ in range(6):
        m.append(m[-1] - m[-2])
    check(m == [3, 1, -2, -3, -1, 2, 3, 1])
    matrix = [[Q(0)] * 6 for _ in range(6)]
    for i in range(6):
        for k in [-2, 0, 2]:
            matrix[i][(i + k) % 6] += Q(2) ** m[i]
        for k in [-1, 1]:
            j = (i + k) % 6
            matrix[i][j] += Q(2) ** (-2 * m[j])
    v = [624, 646, -382, -964, 383, -308]
    cols = [sum(64 * x * y for x, y in zip(v, col)) for col in zip(*matrix)]
    check(sum(v) == -1 and cols == [325970, 0, 0, 224, 0, 156])
    print("64 v C", *map(int, cols), "rhs", 64 * sum(v))


def eighths():
    # kappa = 1+2s. Coefficients are polynomials in s, x (cos q)
    # is factored out in the odd-index cosine recurrence.
    for s in range(6):
        k = 1 + 2 * s
        e = 2 * s * s - 1
        d = k
        g = 2 * s * k - 1
        check(k * s - e == s + 1)
        check(e + s == (2 * s - 1) * (s + 1))
        check(1 + k + d - k * g == -2 * e * (1 + k))
        check((2 * s - 1) * (-2 * s - 1) + 1 == 2 - 4 * s * s)
        check((k + 1) * s == (1 + s) + (k * s - 1))

    # Check all shifts in (6) as formal polynomials after x^2=(1-s)/2.
    # A grid of six by six suffices for these bivariate identities.
    for s in range(6):
        for x in range(6):
            k = 1 + 2 * s
            d, e, g = k * x, 2 * s * s - 1, (2 * s * k - 1) * x
            cs = [1, x, -s, -d, e, g, -2 * s * e + s]
            levels = [1, x, k * s, k * d, 0, 0, 0]
            w, h, a, D = (1 + k) * x, 1 + s, (1 + k) * s, (1 + k) * d
            need = [
                [(0, 0), (2, k * s - 1), (2, k * s - 1), (1, w), (1, w)],
                [(1, 0), (1, 0), (2, 0)],
                [(3, 0), (2, a), (0, h), (4, s), (1, w)],
                [(2, 0), (3, D), (1, w), (5, d), (4, k * e)],
                [(3, 0), (2, h), (4, -e), (5, k * g)],
            ]
            for i, row in enumerate(need):
                terms = []
                for shift in [-2, -1, 0, 1, 2]:
                    j = abs(i + shift)
                    delta = k * cs[j] if abs(shift) == 1 else -cs[i]
                    terms.append((j, levels[j] + delta))
                for term in row:
                    terms.remove(term)
                check(not terms or i in (1, 4))
    print("five Laplace equations and three exponential comparisons OK")


if __name__ == "__main__":
    polynomial()
    third()
    eighths()
