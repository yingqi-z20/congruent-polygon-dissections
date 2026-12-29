"""Optional exact checks of formulas in 11.md, 12.md and 22.md (SymPy)."""

import sympy as sy

if not __debug__:
    raise RuntimeError("run without -O")

k, x, y, m, n = sy.symbols("k x y m n")
U = 1 + k + k * k
l = (1 + 2 * k) / U
r = (1 - k * k) / U
s = l - r
a = (1 - k) / 3
b = (1 + 2 * k) / (3 * (1 + k))
c = 1 - a - b
tau = l * a
A0, A1 = l - tau, r - tau


def same(left, right):
    assert sy.cancel(left - right) == 0, (left, right)


# Reflection on the three barycentric coordinates, including displacements.
# The formula on points is A0-s*x-l*y, A1-r*x+s*y, -tau+l*x+r*y.
A = sy.Matrix([[A0, A1, -tau], [A1, -tau, A0], [-tau, A0, A1]])
R = sy.Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
P = sy.Matrix((1 - x - y, x, y))
X = sy.Matrix((-x - y, x, y))
V = sy.Matrix((1, 0, 0))
Q = A * P
for z in list(A * A - sy.eye(3)) + list(A * R - R**2 * A):
    same(z, 0)
for i, v in enumerate((A0 - s * x - l * y, A1 - r * x + s * y, -tau + l * x + r * y)):
    same(Q[i], v)
for i, j in enumerate((1 - s, -(1 + r), l)):
    same(Q[i] - P[i], j * (x - k * y - a))
same((A * X + X)[1], k * (A * X + X)[2])
same(l**2 - l * r + r**2, 1)
same(3 * tau, l + r - 1)
same(tau, r * b)
same(c, a + k * b)
same(1 - b, (1 - a) / (1 + k))
same(s - r * k, k)
same(l * (1 - s) - r, -s * (l - 1))
same((1 + s) / 3, A0 - l / 3)
same(r * (b - c) / k, (1 - k) ** 2 / (3 * U))
same(a / (1 - s), U / 3)
same(tau / (l - 1), (1 + 2 * k) / (3 * k))

# The two crossings in section 4 of 12.md.
E = sy.Matrix((-m - n, m, n))
J = A * (V + E) - (V + X)
K = Q - (V + E)
for j in (1, 2):
    for z in list(K + A * J):
        same(z, 0)
    direction = sy.Matrix((-1, 1, 0)) if j == 2 else sy.Matrix((-1, 0, 1))
    rate = l if j == 2 else s
    for z in list(
        A * (V + X - direction * K[j] / rate) - (V + E - direction * J[j] / rate)
    ):
        same(z, 0)
# Change of variable used in boxes.py.
p = A1 / tau
same(k, (2 - p) / (2 * p - 1))
same(tau, (p - 1) / (p * p - p + 1))
same(l, 1 + (2 - p) * tau)
same(r, (1 + p) * tau)
same(s, 1 - (2 * p - 1) * tau)
same(b, 1 / (1 + p))

# Final bounds in 11.md.
C = 1 + 1 / l
g = 3 * k**3 + 2 * k**2 - k - 1
f = 3 * k**5 + 10 * k**4 + 21 * k**3 + 9 * k**2 - 10 * k - 6
same((1 - a) * (s - r * C) - a * (2 * l + k * s), f / (3 * (2 * k + 1) * U))
same(s - k * r * C, k * k * (k + 2) / (2 * k + 1))
same(
    (C * tau + s * a) / (s + r * C) - c / (1 + k),
    k * (k + 2) * g / (3 * (k + 1) ** 2 * (k**3 - k**2 - 2 * k - 1)),
)
same(
    3 * (a + (c / (1 + k) - a) / (1 + l)) - (1 - b),
    (1 + k - k**2 - 4 * k**3) / (3 * (k + 1) ** 3),
)
lo, hi = sy.Rational(6464, 10000), sy.Rational(6465, 10000)
assert g.subs(k, lo) < 0 < g.subs(k, hi)
assert f.subs(k, sy.Rational(2, 3)) < 0
assert 1 + lo - hi**2 - 4 * hi**3 > 0
print("Symbolic formulas and rational bounds checked.")

# Two forced prototype points in section 7 of 11.md.
same(3 * tau * (l + s) - (l * l - s), 1 + 2 * r * s - l)
same(A1, a + r * a)
same(s * tau + r * A1, A1)
same((1 - s * s / l) / r, (k**3 + 3 * k * k + 4 * k + 1) / ((k + 1) * (2 * k + 1)))
same(3 * (k + 1) * (2 * k + 1) - 2 * (k**3 + 3 * k * k + 4 * k + 1), 1 + k - 2 * k**3)
same(b - a, s * a / r)
same(l * A1, tau + r * tau)
assert all(
    poly.subs(k, lo) > 0
    for poly in (b - a - sy.Rational(1, 3), s - r, s - sy.Rational(1, 2))
)
u, w, z, f, g = sy.symbols("u w z f g")
d = sy.Matrix((-u - f - g, u + f, g))
e = sy.Matrix((-f - g - w, f, g + w))
v = sy.Matrix((1 - u - z, u, z))
L = R * A
q = R**2 * (L * v - d) - e
for val in list(L * L - sy.eye(3)) + list(q - (A * v - R**2 * d - e)):
    same(val, 0)
same(q[1], A1 - r * u + s * z - g - f)
same(q[2], -tau + l * u + r * z + u + f - w)
same((A * q)[2], z + r * (u - w) - s * f - l * g)
same(
    s * (q[2] - u - f - g).subs(z, (g + f - A1 + r * u) / s),
    u - s * w + r * f - (s - r) * g - A1,
)
same(1 - A0, (1 - s) * a)
same(s * l + r * r, 1)
same(r * r * u / l - s * (a - r * u / l), r * u - s * a)
print("Two-point identities checked.")


# Substitute k=(start+y)/(1+y) with y positive to check the entire
# open interval (start,1) by the signs of the polynomial coefficients.
def positive(expr, start):
    num, den = sy.cancel(expr.subs(k, (start + y) / (1 + y))).as_numer_denom()
    sign = sy.sign(sy.Poly(den, y).LC())
    for val in (num, den):
        assert all(t * sign >= 0 for t in sy.Poly(val, y).all_coeffs()) and val != 0, (
            expr
        )


for expr in (
    s - r,
    2 * s - 1,
    b - a - sy.Rational(1, 3),
    s / l - sy.Rational(2, 3),
    s / l**2 - sy.Rational(1, 2),
    1 + k - 2 * k**3,
):
    positive(expr, lo)

for expr in (
    r,
    s,
    l - 1,
    r - (l - 1),
    l - s,
    b - c,
    c - sy.Rational(1, 3),
    sy.Rational(1, 2) - b,
):
    positive(expr, 0)

# Endpoint monotonicity with respect to p in section 6 of 12.md.
for expr in (tau, r, a, -s, -k, -b, -c):
    positive(sy.cancel(sy.diff(expr, k) / sy.diff(p, k)), 0)
print("Coefficient signs and monotonicity checked.")
