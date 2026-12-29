"""Independent symbolic expansion for the inhomogeneous equations of II and IV.
A,I are the real and purely imaginary *summands* of a. Similarly B,U and C,V.
d is the real part of the centre. h denotes the reflected Fourier weight.
"""

import sympy as sy
from bands import x, X, y, Y, z, Z, q, p, kform

A, I, B, U, C, V, d, h = sy.symbols("A I B U C V d h")
planes = [
    {C: 0, V: 0, A: 0},
    {C: 0, V: 0, B: 0},
    {A: C, I: 0, V: 0},
    {B: C, U: 0, V: 0},
    {A: C, I: V, B: C, U: -V},
    {A: C, I: -V, B: C, U: V},
]


def build(ty):
    term, ent = kform(ty)
    a, b, c = A + I, B + U, C + V
    o = d + 2 * (I + V) / 5
    sub = {
        x: a + q * b,
        y: a - q * b,
        X: A - I + (B - U) / q,
        Y: A - I - (B - U) / q,
        z: 2 * c,
        Z: 2 * (C - V),
    }

    def clean(f):
        assert not f.has(sy.Float)
        return sy.cancel(f.subs(sub))

    den = 4 * p * p + 7 * p + 4 if ty == 2 else 2 * p * p + p + 2
    M = sy.Matrix([[clean(ent(l, k) * den / 6) for k in [1, -1]] for l in [1, -1]])
    L = sy.Matrix([[1, -1]])
    e = sy.Matrix([1, h])
    D = sy.diag(2 * d - o, o)
    g = term(0).inv() * e
    first = sy.Matrix(
        [
            clean(
                (
                    L
                    * (
                        D ** (1 - r) * sy.diag(o, 2 * d - o) ** r * e
                        - term(0, r, 1 - r) * g
                    )
                )[0]
            )
            for r in (1, 0)
        ]
    )
    g = term(3).inv() * e
    second = clean(
        (
            L
            * (
                D**2 * e / 2
                - term(3, 0, 2) * g
                - term(2, 0, 1) * term(2).inv() * (D * e - term(3, 0, 1) * g)
            )
        )[0]
    )
    # Re-use p for x=q^2 p in second only.
    return M, first, sy.cancel(second.subs(p, p / q**2))


def coeff(f):
    return tuple(
        sy.factor(y) for y in sy.Poly(sy.cancel(f).as_numer_denom()[0], p).all_coeffs()
    )


def run(ty):
    M, E, G = build(ty)
    s = 3 - ty
    print("type", ty)
    for m in range(5 + (ty == 4)):
        m0 = planes[m]
        R = M.subs(m0).applyfunc(sy.cancel)
        assert all(not f.has(q) for f in R)
        J = E.subs(m0)
        T = sy.cancel(G.subs(m0))
        det = sy.factor(J[0] * R[1, 1] - J[1] * R[0, 1])
        print("case", m)
        print("B", *[sy.factor(f) for f in R], sep=" / ")
        assert sy.cancel(R.det()) == 0 and R[1, 1] != 0
        print("det(first, Bcol2)", det)
        if m in (0, 2):
            assert all(
                sy.expand(R[0, j] - (1 if m == 2 else -1) * R[1, j]) == 0
                for j in [0, 1]
            )
            print("second", sy.factor(T))
        if m == 1:
            print("first+ at -1", sy.factor(J[0].subs({p: -1, h: -1})))
        if m in (1, 3):
            print("at o=0", sy.factor(T.subs({d: 0, I: 0})))
            print("U real a", coeff(T.subs({I: 0, h: -s / (p * q)})))
        if m >= 3:
            extra = {
                3: {d: 2 * (A + s * C) / 5},
                4: {d: 4 * C / 5 if ty == 2 else 0},
                5: {d: 0},
            }
            print("U", coeff(T.subs(extra[m]).subs(h, -s / (p * q))))
            if m >= 4 and ty == 4:
                print("W", coeff(T.subs(h, -1)))
    print()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    run(2)
    run(4)
