"""Exact auxiliary checks for the second term. No dissection search or proof assistant."""
from fractions import Fraction as Q
from math import isqrt


def check(condition, message):
    if not condition:
        raise ValueError(message)


def atan_bounds(q, pairs=32):
    x = Q(1, q)
    lower = sum((-1) ** j * x ** (2 * j + 1) / (2 * j + 1)
                for j in range(2 * pairs))
    return lower, lower + x ** (4 * pairs + 1) / (4 * pairs + 1)


def sqrt_bounds(x, digits=60):
    z = 10 ** digits
    d = isqrt(x.numerator * z * z // x.denominator)
    return Q(d, z), Q(d + 1, z)


def certify(prefix, lo, hi, digits):
    scale = 10 ** digits
    number = (lo * scale).__floor__()
    check(lo < hi and hi * scale < number + 1, prefix)
    print(f"{prefix} in ({number // scale}.{number % scale:0{digits}d}, "
          f"{(number + 1) // scale}.{(number + 1) % scale:0{digits}d})")


def constants():
    # Machin's formula, with alternating Taylor remainders.
    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    pl, ph = 16*a - 4*d, 16*b - 4*c
    sl, sh = sqrt_bounds(Q(3))
    il, ih = 2*pl - 7*sh/2, 2*ph - 7*sl/2

    # Independent expansion of int_0^1 r^4 / sqrt(1-r^2/4) dr.
    # Coefficient of r^(4+2j) is C(2j,j)/16^j.
    term, partial = Q(1), Q(0)
    for j in range(90):
        partial += term / (5 + 2*j)
        term *= Q(2*j+1, 8*(j+1))
    end = partial + Q(4, 3)*term/(5 + 180)
    check(partial < ih and end > il, "two integral enclosures disagree")
    check(end-partial < Q(1, 10**54), "insufficient binomial accuracy")
    certify("integral", il, ih, 16)
    gl = sqrt_bounds(pl*il)[0]
    gh = sqrt_bounds(ph*ih)[1]
    certify("gamma", gl, gh, 16)
    certify("4 gamma / pi^2", 4*gl/ph**2, 4*gh/pl**2, 16)
    certify("2 gamma / pi^2", 2*gl/ph**2, 2*gh/pl**2, 16)
    check(gl > Q(4, 5), "stated example c=4/5")
    # Explicit robustness bound in the review note.
    eps = Q(1, 10**5)
    check(pl*(il-128*eps) > Q(82, 100)**2, "smoothed coupling margin")


def angles():
    s = Q(9, 10)
    A = (1-s*s)/2
    check(1-A*A-s*s-2*A*s == Q("0.009975"), "s curvature")
    check(A*s == Q("0.0855"), "s curvature")
    c = Q("0.90")
    check((1+s*s-Q("0.38")**2)/(2*s) > c, "s-angle cosine bound")
    check((1-A*A-s*s)*c-A*s*(1+c*c) > 0, "s curvature sign")

    def ratio_squared(r):
        return r*r*(4-r*r) / ((r*r-(1-s)**2)*((1+s)**2-r*r))
    high = ratio_squared(Q("0.15"))
    low = ratio_squared(Q("0.30"))
    check(high > Q("1.9") and low < Q("1.3"), "two-step contraction")
    print("squared derivative ratios at t=1:", high, low)

    # sin x lies between x-x^3/6 and x on these angles.
    lo, hi = Q("0.05"), Q("0.15")
    for radius, rmin in ((Q(1), Q("0.09")), (s, Q("0.13"))):
        radius2_lo = (1-radius)**2 + 4*radius*(lo-lo**3/6)**2
        radius2_hi = (1-radius)**2 + 4*radius*hi**2
        check(radius2_lo > rmin*rmin and radius2_hi < Q("0.33")**2,
              "local path margin")

    # Exponents are checked separately from the implicit multiplicative constants.
    loss = Q(1, 100)
    check(Q(1, 16) > 2*loss and Q(1, 6)-Q(1, 16) > Q(1, 16), "Fourier cut")
    check(Q(1, 20) > loss and 120*loss > 1, "error recursion")


if __name__ == "__main__":
    constants()
    angles()
    print("Exact auxiliary checks passed.")
