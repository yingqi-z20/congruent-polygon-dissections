"""Rational linear relaxations for the tilted D3 case."""

from argparse import ArgumentParser
from fractions import Fraction as F
from time import perf_counter

import z3


def Z(q):
    return z3.Q(q.numerator, q.denominator)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def rot(x, j):
    return tuple(x[(i - j) % 3] for i in range(3))


def coeff(p):
    """Endpoint values. Bound l separately because it is not monotone."""
    tau = (p - 1) / (p * p - p + 1)
    k = (2 - p) / (2 * p - 1)
    a = (1 - k) / 3
    b = 1 / (1 + p)
    c = 1 - a - b
    return (
        tau,
        (p + 1) * tau,
        1 - (2 * p - 1) * tau,
        k,
        a,
        b,
        c,
    )


def make(case, p, q, arithmetic=6):
    """Necessary conditions over one closed interval [p,q] of A1/tau."""
    assert case in ("12a", "12b") and 1 <= p < q <= 2
    assert isinstance(p, F) and isinstance(q, F)
    g = z3.SolverFor("QF_LRA")
    g.set("arith.solver", arithmetic)

    def put(*a):
        g.add(*a)

    ta, r0, s1, k1, a0, b1, c1 = map(Z, coeff(p))
    tb, r1, s0, k0, _, b0, c0 = map(Z, coeff(q))
    l0 = 1 + Z(2 - q) * ta
    l1 = 1 + Z(2 - p) * tb
    tau, A1 = z3.Reals("tau A1")
    A = (1 - A1 + tau, A1, -tau)
    r, s, l = A1 + tau, 1 - 2 * A1 + tau, 1 - A1 + 2 * tau
    put(
        tau >= ta,
        tau <= tb,
        A1 >= Z(p) * tau,
        A1 <= Z(q) * tau,
        tau > 0,
        A1 > tau,
        A1 < 2 * tau,
        r < 1,
        s > 0,
        s < 1,
        l > 1,
    )
    # m is lambda in the text. mi,M and ni,N are the coordinate
    # extrema of P and SP, respectively. F1,F2 stand for lt,rt.
    h, t, m = z3.Reals("h t m")
    H = 1 - t
    put(h <= 1 - b0, m >= 0, t > 0, t <= Z(F(1, 3)), t >= a0, t >= tau / l1)
    M = (1, *z3.Reals("M1 M2"))
    mi = (h, 0, 0)
    N = (A[0], *z3.Reals("N1 N2"))
    ni = (*z3.Reals("n0 n1"), -tau)
    for j in (1, 2):
        put(M[j] <= 1 - h, M[j] >= t)
    put(
        ni[0] >= l0 * h - tau,
        ni[1] >= r0 * h - tau,
        N[1] <= A[0] - s0 * h,
        N[2] <= A[0] - l0 * h,
        ni[0] <= A[0] - l0 * M[2],
        ni[0] <= A[0] - s0 * M[1],
        ni[1] <= A1 - r0 * M[1] + s1 * (1 - h - M[1]),
        N[2] >= l0 * M[1] - tau,
        N[1] >= A1 + s0 * M[2] - r1 * (1 - h - M[2]),
    )
    F1, F2 = z3.Reals("lt rt")
    for val, lo, hi, true in ((F1, l0, l1, l), (F2, r0, r1, r)):
        put(
            lo * t <= val,
            val <= hi * t,
            val <= lo * t + (true - lo) / 3,
            val >= hi * t + (true - hi) / 3,
        )
    put(F1 > t, F2 < t, F1 >= tau, F1 - F2 < t)
    V = (1, 0, 0)

    def transform(x, u):
        put(
            u[2] >= l0 * x[1] + r0 * x[2],
            u[2] <= l1 * x[1] + r1 * x[2],
            u[1] >= s0 * x[2] - r1 * x[1],
            u[1] <= s1 * x[2] - r0 * x[1],
            -u[0] >= s0 * x[1] + l0 * x[2],
            -u[0] <= s1 * x[1] + l1 * x[2],
        )

    def makev(name):
        a, b, c, d = z3.Reals(name + "1 " + name + "2 " + name + "s1 " + name + "s2")
        x = (-a - b, a, b)
        u = (-c - d, c, d)
        transform(x, u)
        Q = add(A, u)
        put(
            a >= 0,
            b >= 0,
            a + b >= t,
            a + b <= h - m,
            d > a,
            c < b,
            -u[0] > b,
            Q[1] >= m + F2,
            Q[0] >= m + F1,
            Q[2] >= m,
            Q[0] <= H,
            a + t <= H,
            b + t <= H,
            Q[2] + F1 <= H,
            Q[1] + F1 - F2 <= H,
        )
        put(c + a >= k0 * (d + b), c + a <= k1 * (d + b))
        return x, u

    d, U = makev("d")
    e, W = makev("e")
    i, j = map(int, case[:2])
    K = ((i, d, U), (j, e, W))
    for o, x, u in K:
        if o == 1:
            # The axis after R is x0-k*x1=a.
            put(x[1] > 0, -x[0] + k0 * x[1] + (1 + k0) * t <= 1 - a0)
        if case == "12b":
            put(x[1] > m, x[2] > m, A[2] + u[2] < x[1], A1 + u[1] > x[2], u[1] > 0)
    if case == "12a":
        put(
            -e[0] >= b0,
            e[2] >= c0,
            3 * e[2] > 1,
            3 * d[1] <= 1,
            3 * d[2] <= 1,
            -d[0] + k0 * d[1] <= c1,
        )
        put(d[1] >= (1 - k1) * (1 - k1) / (3 * (1 + k1 + k1 * k1)))
    if case == "12b":
        w = e[2] + k0 / (1 + k0) * e[1]
        put(
            h < b1,
            h <= b1 * (1 - w / c1),
            2 * e[2] <= b1,
            -3 * e[0] <= 1,
            s > r,
            M[1] >= 1 - b1 + w,
            ni[1] <= -r0 * w,
            ni[1] < 0,
        )
        for o, x, u in K:
            put(u[1] >= m + r0 * w, x[1] + t <= b1 - w)
    if i != j:
        # From the signs of the axial projections
        X, Y = sub(d, e), sub(U, W)

        def branch(sign):
            return z3.And(
                sign * X[0] < 0,
                sign * X[2] > 0,
                sign * Y[0] < 0,
                sign * Y[2] > 0,
                sign * (X[2] + Y[1]) >= 0,
                sign * (X[1] + Y[2]) >= 0,
            )

        put(z3.Or(branch(1), branch(-1)))
    if case == "12b":
        z1 = e[2] - A[2] - U[2]
        z2 = d[2] - A[2] - W[2]
        put(
            z3.Or(
                z3.And(
                    d[2] < e[2],
                    U[1] < W[1],
                    z2 < 0,
                    A1 + W[1] > d[1],
                    A[0] + W[0] <= 1 + d[0] - t,
                    d[1] >= d[2],
                    h <= d[2] - d[0],
                ),
                z3.And(
                    d[2] > e[2], z1 < 0, A1 + U[1] > e[1], A[0] + U[0] <= 1 + e[0] - t
                ),
            )
        )
        put(
            z3.Or(
                z3.And(d[2] > e[2], h == m - d[0]), z3.And(d[2] < e[2], h == m - e[0])
            )
        )
    # Support coordinates
    for k in range(3):
        left = []
        right = []
        for o, x, u in K:
            for rj, y, mn, mx in [((k - o) % 3, x, mi, M), ((k + o) % 3, u, ni, N)]:
                lo = mn[rj] + y[rj]
                hi = mx[rj] + y[rj]
                put(lo >= m, hi <= H)
                left.append(lo == m)
                right.append(hi == H)
        put(z3.Or(*left), z3.Or(*right))

    def cap(x, u):
        P = add(V, x)
        Q = add(A, u)
        return (
            (sub(P, (t, 0, 0)), add(P, (0, t, t))),
            (sub(Q, (F1, F2, 0)), add(Q, (0, F1 - F2, F1))),
        )

    def apart(I, J, k):
        return z3.Or(
            [
                v
                for a in range(3)
                for v in (I[0][a] >= J[1][(a - k) % 3], I[1][a] <= J[0][(a - k) % 3])
            ]
        )

    D, SD = cap(d, U)
    E, SE = cap(e, W)
    put(z3.Or(apart(D, SE, -i - j), apart(E, SD, -i - j)), apart(D, E, j - i))

    def admissible(p, f):
        return z3.And(
            [
                w
                for a, mn, mx in [(p, mi, M), (f, ni, N)]
                for k in range(3)
                for w in (a[k] >= mn[k], a[k] <= mx[k])
            ]
        )

    def cover_vertex(x, y, k):
        # x=V+v, y=Sx. Test which placement can cover R^k x.
        choices = []
        for o, v, u in K:
            for fl in (False, True):
                rx, ry, n = (y, x, -k - o) if fl else (x, y, k - o)
                p = sub(rot(rx, n), v)
                f = sub(rot(ry, -n), u)
                constraints = [admissible(p, f)]
                if fl:
                    constraints.append(p[0] < 1)
                choices.append(z3.And(constraints))
        return z3.Or(choices)

    for o, v, u in K:
        for k in range(3):
            if k != o:
                put(cover_vertex(add(V, v), add(A, u), k))
    return g


def main():
    if not __debug__:
        raise ValueError("run without -O")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--arith-solver", type=int, choices=(2, 6), default=6)
    arithmetic = parser.parse_args().arith_solver
    print("Z3", z3.get_version_string(), "arith.solver", arithmetic)
    for case in ("12a", "12b"):
        start = perf_counter()
        for j in range(24):
            lo = F(24 + j, 24)
            hi = F(25 + j, 24)
            solver = make(case, lo, hi, arithmetic)
            status = solver.check()
            print(case, lo, hi, status, flush=True)
            assert status == z3.unsat
        print(case, "24 intervals", round(perf_counter() - start, 2), "seconds")


if __name__ == "__main__":
    main()
