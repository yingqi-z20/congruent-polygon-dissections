"""Boundary compatibility for family C. No inverses of possibly singular moment blocks."""

import sympy as S
from bands import kform, q, p, x, X, y, Y, z, Z

H, o, O, h, v, e = S.symbols("H o O h v e")
sub = {y: 0, Y: 0, z: x + H, Z: X - H / q}
term, ent = kform(3)
D = q * p**3 + (q - 1) * (p**2 - p) + 1
A = H * D + 2 * q * p * (p * x - X)
B = H * S.cancel(D.subs(p, 1 / p) * p**3) + 2 * q * p * (x - p * X)


def check_schur():
    den = 2 * q * q * (p * p + 3 * p + 1)
    for i, j, u in [
        (1, -1, -3 * H * A),
        (-1, 1, -3 * q * H * B),
        (1, 1, 3 * q * H * A),
        (-1, -1, 3 * H * B),
    ]:
        assert S.cancel(den * ent(i, j).subs(sub) - u) == 0
    assert S.expand(A - B.subs(p, 1 / p) * p**3) == 0
    print("Four second order entries verified")


def build():
    def mat(j, k=0):
        return term(j, k).subs(p, v / q**3).subs(sub)

    M, N, L = [mat(j) for j in (3, 4, 5)]
    m, n = [S.factor(u.det()) for u in (M, N)]
    assert S.expand(m + 3 * (v * v - v + 1) / v) == 0
    assert S.expand(n + 2 * (q * q * v * v + 1) / (q * v)) == 0
    ell = S.Matrix([[1, -1]])
    assert ell * L == S.zeros(1, 2)
    I = S.Matrix([1, h])
    J = S.diag(o, O)
    a = M.adjugate() * I
    b = N.adjugate() * (m * J * I - mat(3, 1) * a)
    c = (ell * (m * n * J * J * I / 2 - n * mat(3, 2) * a - mat(4, 1) * b))[0]
    f = S.cancel(q * v * v * c / 3)
    assert S.degree(f, v) <= 4
    assert S.degree(f, h) == 1
    assert S.cancel(f.subs({o: 0, O: 0, h: -v})) == 0
    return f


def red(a):
    return S.rem(S.expand(a), e**2 - e + 1, e)


def high(f):
    # h=1, normalise by H.
    F = S.Poly(S.cancel(f.subs(h, 1).subs({x: o - O, X: O - o, H: 1})), v)
    assert F.degree() == 3 and F.nth(0) == 0
    assert (
        S.cancel(q * F.nth(2) - (q - 1 + q * (O + o)) * (q + 1 + 2 * q * (o - O))) == 0
    )
    u = F.nth(1)
    assert (
        S.cancel(u.subs(O, o + (q + 1) / (2 * q)) + 3 * (q * q - 1) / (4 * q * q)) == 0
    )
    u, w = [a.subs(O, (1 - q) / q - o) for a in (u, F.nth(3))]
    assert (
        S.cancel(
            S.resultant(u, w, o) + 288 * (q * q - 1) ** 2 * (q**4 - q * q + 1) / q**2
        )
        == 0
    )
    print("h = 1: resultant and constant verified")
    # h=-1
    F = S.Poly(
        S.cancel(f.subs(h, -1).subs({x: o - e * O - H, X: O - (1 - e) * o + H / q})), v
    )

    def zero(a):
        return red(S.cancel(a).as_numer_denom()[0]) == 0

    assert F.degree() == 4
    assert zero(q * F.nth(0) - o * (H * e + (1 - e) * o * q))
    assert zero(q * F.nth(4) - O * q**3 * (H * e - H + O * e))
    assert zero(
        F.nth(1).subs({H: e - 1, o: e / q, O: 1})
        + (q - 1) * (1 + e) * (q - (1 - e)) / q**2
    )
    print("h = -1: extremes and next coefficient verified")
    # h=1/v
    F = S.Poly(S.cancel(v * f.subs(h, 1 / v).subs(H, o - x + q * (X - O))), v)
    assert F.degree() == 5
    assert S.cancel(q * F.nth(0) - (O - X) * (x - o)) == 0
    assert S.cancel(F.nth(5) + q**4 * F.nth(0)) == 0
    print("h = 1/v: extremes verified")


def minus_v(f):
    # o=e*O/q, divide x, X, H and o by O
    G = S.Poly(S.cancel(q * q * f.subs(h, -v).subs({o: e / q, O: 1})), v)
    F = S.Poly(sum(red(a) * v**j for (j,), a in G.terms()), v)
    assert F.degree() == 5 and S.expand(F.nth(5) + q**4 * (H - 1)) == 0
    assert S.expand(F.nth(0) - H * e - e + 1) == 0
    for a, sign in [(5, 1), (5, -1)]:
        F0 = F.rem(S.Poly(v**a - sign, v))
        M, b = S.linear_eq_to_matrix(F0.all_coeffs(), (H, x, X))
        det = M.row_join(b)[:4, :].det(method="berkowitz")
        assert S.expand(red(det) + 4 * q**9 * (e - 2)) == 0
    print("h = -v: extremes and two determinants verified")
    row = S.expand(F.eval(-1) / 3)
    C = 2 * q * (x - X) + H * (q + 1) - 5 * (e - q)
    M, b = S.linear_eq_to_matrix([A, B, C, row], (H, x, X))
    R = red(M.row_join(b).det(method="berkowitz"))
    for k in range(6, 54, 6):
        for t in (9, 45):
            W = S.rem(R.subs({p: q**k, e: q**t}), q**18 - q**9 + 1, q)
            assert W != 0
            print("order 54: p=q^%d, e=q^%d, leading term %s" % (k, t, S.LT(W, q)))


if __name__ == "__main__":
    check_schur()
    f = build()
    high(f)
    minus_v(f)
    print("ok")
