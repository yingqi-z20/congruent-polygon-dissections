"""Exact supplementary calculations for D5六等分.md. Use Python 3.10+ and SymPy.
No random sampling or numerical tolerances. Run with assertions enabled.
"""
import itertools as it
import sympy as s

if not __debug__:
    raise RuntimeError("Run without -O to keep the certificate checks enabled.")

M, zero, eye = s.Matrix, s.zeros, s.eye
H, V = M.hstack, M.vstack
I = eye(4)
E = [I[:, i] for i in range(4)]
e = E[0]
R = M([[0, 0, 0, -1], [1, 0, 0, -1], [0, 1, 0, -1], [0, 0, 1, -1]])
C = H(e, R**4*e, R**3*e, R**2*e)
powers = [R**j for j in range(5)]
assert C*R*C == R**4 and R**5 == I and C*C == I
real_basis = [e, (R + R**4)*e]
P = M(5, 5, lambda i, j: int((j-i) % 5 == 1))
A = eye(5) + P + P.T
B = A.inv()
F = 2*eye(5) + P
Fi = F.inv()
G = F.T
samples = [
    (-4, -2,  2,  1), (-1, -1,  0,  2), (3, 1, 0, 2),
    (-3, -3, -4, -2), ( 1,  0,  0,  1), (-4, -4, 2, -4),
    ( 3, -4, -4,  4), (-3, -2,  1,  1), (-4, -1, 2, -3),
]


def had(x, *args):
    for y in args:
        x = x.multiply_elementwise(y)
    return x


def circ(x, a, b=None, c=None):
    """The cyclic array with slots 0,1,−1 carrying a,b,c in that order."""
    z = zero(4, 1)
    w = H(a, z if b is None else b, z, z, z if c is None else c)
    return V(*[(x*r*w)[:, [(k-j) % 5 for k in range(5)]] for j, r in enumerate(powers)])


def initial(x, i, j):
    z = (powers[i] + powers[j]).inv()*e
    return circ(x, -e, z, C*z)


def projector(z):
    cols, rows = list(z.rref()[1]), list(z.T.rref()[1])
    assert len(cols) == len(rows) == 3
    y = H(*z.T.nullspace()).T
    f = H(*z.nullspace())
    g = eye(5)[:, cols]*z[rows, cols].inv()*eye(5)[rows, :]
    assert z*g*z == z
    return lambda a: (y*a*f).reshape(4, 1), g


pairs = [(i, j) for i in range(4) for j in [i] + list(range(i))]


def sym(v):
    t = zero(4)
    for (i, j), a in zip(pairs, v, strict=True):
        t[i, j] = t[j, i] = a
    return t


def basis(polys, variables):
    return s.groebner(list(polys), *variables, domain=s.QQ, order='lex')


def contains(gb, expr):
    return gb.reduce(s.expand(expr))[1] == 0


def first_order():
    x = M([[1, 2, 3, 4]])
    ranks = [initial(x, i, j).rank() for i, j in it.combinations(range(5), 2)]
    assert ranks == [3, 4, 4, 4, 5, 5, 4, 5, 4, 3]
    print("First-order ranks", ranks, flush=True)


def zero_z():
    # For each pair check the product of two determinants modulo a prime.
    done = set()
    for q, r in [(61, 9), (101, 95)]:
        assert s.isprime(q) and r != 1 and r**5 % q == 1

        def omega(k):
            return pow(-r**3, k, q)

        h, f = zero(5), zero(5)
        for j in range(5):
            h[j, (j+1) % 5], h[j, (j-1) % 5] = pow(r, j, q), -pow(r, -j, q)
            f[j, (j+1) % 5], f[j, (j-1) % 5] = pow(r, -j, q), -pow(r, j, q)
        im = A.inv_mod(q)
        a, b, c, d = [u*im*v - had(u, v) for u in (h, f) for v in (h, f)]
        for i, j in it.combinations(range(5), 2):
            u = -(omega(i-j)+omega(j-i)+omega(i+j+2)+omega(-i-j-2))*pow(2, -1, q) % q
            roots = [v for v in range(q) if (v*v-u*u+1) % q == 0]
            if roots and all((omega(-i-j)*a + pow(r, -1, q)*(u+v)*b +
                              r*(u-v)*c + omega(i+j)*d).det() % q for v in roots):
                done.add((i, j))
    assert len(done) == 10
    print("Distinct directions, Z = 0, ten determinant products nonzero", flush=True)


def distinct():
    blocks, second, left, right = [], [], [], []
    for xrow in samples[:6]:
        x = M([xrow])
        z = initial(x, 0, 1)
        proj, g = projector(z)
        t = [circ(x, 0*e, a, -C*a) for a in E]
        h = [circ(x, a) for a in real_basis]
        blocks.append((z, proj, g, t, h))
        second.append(H(*[proj(-had(z, a)) for a in h],
                        *[proj(a*B*b - had(a, b)) for a in t for b in t]))
        assert proj(had(z, z, z)) == zero(4, 1)
        # Polarize each pure T or W quadratic term.
        for result, fun in [
            (left, lambda a: proj(-had(z, a, a)/8 + a*B*had(z, a)/4)),
            (right, lambda a: proj(-had(z, a, a)/8 + had(z, a)*B*a/4)),
        ]:
            diagonal = [fun(a) for a in t]
            result.append(H(*(diagonal[i] if i == j else fun(t[i]+t[j])-diagonal[i]-diagonal[j]
                              for i, j in pairs)))
    assert V(*left).rank() == V(*right).rank() == 10
    reduced, pivots = V(*second).rref()
    assert len(pivots) == 10 and pivots[:2] == (0, 1)
    a, b, c, d, e0, f, g0, h0 = s.symbols("a:h")
    t0, w0 = M([a, b, c, d]), M([e0, f, g0, h0])
    products = (t0*w0.T).reshape(16, 1)
    polys = reduced[2:10, 2:]*products
    # Check the 16 projective charts ordered by first nonzero coordinate.
    for i, j in it.product(range(4), repeat=2):
        assigned = {t0[k]: int(k == i) for k in range(i+1)}
        assigned.update({w0[k]: int(k == j) for k in range(j+1)})
        variables = list(t0[i+1:]) + list(w0[j+1:])
        equations = polys.subs(assigned)
        if not variables:
            assert any(equations)
            continue
        gb = basis(equations, variables)
        if (i, j) == (0, 0):
            assert contains(gb, (g0-1)**2)
            gb = basis(list(equations)+[g0-1], variables)
            consequences = [b-d, c, h0*(3*f-2*h0), (10*h0-9)*d-6*h0+9]
        elif (i, j) == (0, 1):
            consequences = [b + 4*h0/15-1, c, d-b, g0, h0*(2*h0-3)]
        elif (i, j) == (1, 0):
            consequences = [c, d-1, 5*f-3, g0-1, 10*h0-9]
        else:
            consequences = [s.Integer(1)]
        assert all(contains(gb, p) for p in consequences)

    x = s.Symbol("x")
    for number, (p, q, deg_p, deg_q, indices) in enumerate([
        ([1, 1, 0, 1], [1, x, 1, 0], 0, 1, [(0, 1, 6), (0, 2, 6)]),
        ([10*x-9, 6*x-9, 0, 6*x-9], [1, 2*x/3, 1, x], 1, 1,
         [(0, 1, 2), (0, 1, 3), (0, 1, 6)]),
    ]):
        k = (-reduced[:2, 2:]*(M(p)*M(q).T).reshape(16, 1)).applyfunc(s.expand)
        assert list(k) == [[x, 1], [-16*x**2/3+6*x, -4*x**2+16*x-9]][number]
        frows = []
        for z, proj, g, t, h in blocks[:2]:
            u = sum((r*y for r, y in zip(p, t)), zero(5))
            v = sum((r*y for r, y in zip(q, t)), zero(5))
            l = k[0]*h[0]+k[1]*h[1]
            s2 = u*B*v - had(u, v) - had(l, z)
            frows.append(H(proj(-had(z, u, u)/8 + u*B*had(z, u)/4),
                           proj(-had(z, v, v)/8 + had(z, v)*B*v/4),
                           proj(-had(z, l, l)/2 - u*B*l*B*v + s2*g*s2)))
        jmat = V(*frows).applyfunc(s.expand)
        minors = [s.Poly(jmat[list(rows), :].det(), x) for rows in indices]
        gcd = minors[0]
        for minor in minors[1:]:
            gcd = gcd.gcd(minor)
        assert gcd.monic().as_expr() == [x**2-2*x+2, 1][number]
        assert max(m.degree() for m in minors) == 4*(deg_p+deg_q)
    print("Distinct directions, Z nonzero, all projective charts excluded", flush=True)


def repeat_setup(x, i, j):
    z = (powers[i]+powers[j]).inv()*e
    t1 = (2*(z+C*z)+e)/6
    t0 = C*z-2*t1
    zmat = initial(x, i, j)
    proj, g = projector(zmat)

    def sq(v):
        return s.diag(*[(x*r*v*r.T*x.T)[0] for r in powers])

    def evaluate(params, sigma, cubic=True):
        h = (I+R)*(params[0]*real_basis[0]+params[1]*real_basis[1])
        delta = sym(params[2:])
        p2, q2 = (sigma+delta)/2, (sigma-delta)/2

        def expansion(sign, conjugate):
            f0, f1 = sign*t0/4, h+sign*t1/2
            w = p2 if sign == 1 else q2
            if conjugate:
                a, y, w = G, circ(x, C*f0, None, C*f1), C*w*C.T
            else:
                a, y = F, circ(x, f0, f1)
            vv = sq(w)
            return (had(a, y), had(a, y, y)/2 + vv,
                    had(a, y, y, y)/6 + had(y, vv) if cubic else None)

        u1, u2, u3 = expansion(1, False)
        v1, v2, v3 = expansion(-1, True)
        b1, b2, b3 = expansion(-1, False)
        c1, c2, c3 = expansion(1, True)
        l1 = Fi*(v1*F-u1*G)
        assert (u1-b1)*G + (c1-v1)*F == zmat
        s2 = (u2-b2)*G + (c2-v2)*F + (u1-b1)*l1
        if not cubic:
            return proj(s2)
        assert proj(s2) == zero(4, 1)
        l2 = Fi*(v2*F-u2*G-u1*l1)
        s3 = (u3-b3)*G + (c3-v3)*F + (u2-b2)*l1 + (u1-b1)*l2
        return proj(s3 - s2*g*s2)
    return evaluate


def repeated(i, j):
    functions = [repeat_setup(M([v]), i, j) for v in samples]
    empty = zero(12, 1)
    second = []
    for fun in functions:
        assert fun(empty, zero(4), False) == zero(4, 1)
        second.append(H(*(fun(eye(12)[:, k], zero(4), False) for k in range(12))))
    ker = V(*second).nullspace()
    assert len(ker) == 4
    third = []
    for fun in functions:
        constant = fun(empty, zero(4))
        sigma = [fun(empty, sym(eye(10)[:, k]))-constant for k in range(10)]
        positive = [fun(v, zero(4)) for v in ker]
        negative = [fun(-v, zero(4)) for v in ker]
        assert positive == negative
        quadratic = [positive[u]-constant if u == v else
                     fun(ker[u]+ker[v], zero(4))-positive[u]-positive[v]+constant
                     for u, v in pairs]
        third.append(H(*sigma, constant, *quadratic))
    reduced, pivots = V(*third).rref()
    assert pivots[:6] == (0, 1, 2, 3, 4, 7) and pivots[6] >= 10
    reduced = reduced[:len(pivots), :]
    a, b, c, d = variables = s.symbols("a:d")
    parameters = H(*ker)*M(variables)
    delta = sym(parameters[2:])
    vec = M([1] + [variables[u]*variables[v] for u, v in pairs])
    equations = list(reduced[6:, 10:]*vec)
    minors = [delta.minor(u, v) for u, v in pairs]
    gb = basis(equations + minors, variables)
    if i == 3:
        assert contains(gb, s.Integer(1))
        print("Repeated directions, (3,4), polynomial ideal contains 1", flush=True)
        return
    assert contains(gb, (3*b+2*c-4*d)**3)
    assert contains(gb, (3*a-2*c-2*d)**3)
    rules = {a: 2*(c+d)/3, b: (4*d-2*c)/3}
    u = M([1, 1, 0, 1])
    v = M([d-c, (2*c-d)/3, d, (c+d)/3])
    assert (delta.subs(rules) - u*v.T - v*u.T).applyfunc(s.expand) == zero(4)
    assert parameters[:2, :].subs(rules).applyfunc(s.expand) == M([2*c-d, 2*d-c])

    def equations_sigma(sm):
        col = M([sm[k, l] for k, l in pairs])
        return reduced[:, :10]*col + reduced[:, 10:]*vec.subs(rules)

    l = s.Symbol("L")
    eq = equations_sigma(l*u*u.T+v*v.T/l)
    gb = basis([s.expand(l*p) for p in eq], (c, d, l))
    assert contains(gb, l*(8*l-1)) and contains(gb, 4096*d**4-32*d**2+5*l)
    p = M(s.symbols("p0:4"))
    gb = basis(equations_sigma(2*p*p.T).subs({c: 0, d: 0}), p)
    assert all(contains(gb, f) for f in [16*p[0]**2-1, p[1]-p[3], p[2]-p[3],
                                        p[3]*(p[0]-p[3])])
    print("Repeated directions, (0,1), two exceptional shift sets up to signs", flush=True)


def exceptional():
    z = (I+R).inv()*e
    points = list(it.product(range(3), repeat=4))
    tests = [(0, 0, 0, 1), (0, 0, 0, 2), (0, 0, 1, 0), (0, 0, 1, 1),
             (0, 1, 0, 0), (0, 1, 0, 1), (1, 0, 0, 0)]
    for p, integral in it.product((e, R**4*e), (True, False)):
        maps = powers + [r*(-R*C if integral else C) for r in powers]
        offset = I-R if integral else I
        shifts = [(0, -z+p), (0, -z-p), (1, e), (5, C*(z+p)), (5, C*(z-p)), (9, -e)]
        if integral:
            candidates = [H(*[m*M(v) for m in maps]) for v in points]
        else:
            candidates = [(i, M(v)) for i in range(5) for v in points] + [(0, None)]
        for transpose in (True, False):
            active = candidates[:]
            for test in tests:
                if not active:
                    break
                x = M([test])

                def char(v):
                    m = (x*v)[0]
                    assert m.is_integer
                    return pow(2, int(m), 7)

                mat = zero(10)
                for row, r in enumerate(maps):
                    for k, shift in shifts:
                        col = (row+(-1 if row >= 5 else 1)*k) % 5 + 5*((k//5) ^ (row//5))
                        mat[row, col] += char(r*offset*shift)
                if transpose:
                    mat = mat.T
                # Two independent left-kernel vectors modulo 7 via a rank-eight pivot.
                y = mat.row_join(eye(10))
                rank = 0
                for k in range(10):
                    v = next((v for v in range(rank, 10) if y[v, k] % 7), None)
                    if v is None:
                        continue
                    y.row_swap(v, rank)
                    y[rank, :] = (y[rank, :]*pow(int(y[rank, k]), -1, 7)) % 7
                    co = y[:, k]
                    co[rank] = 0
                    y = (y-co*y[rank, :]) % 7
                    rank += 1
                assert rank <= 8
                if rank != 8:
                    continue
                ker = y[8:, 10:]
                assert (ker*mat) % 7 == zero(2, 10)

                def compatible(candidate):
                    if integral:
                        vector = M([char(candidate[:, i]) for i in range(10)])
                    else:
                        i, w = candidate
                        vector = eye(10)[:, 0]
                        if w is not None:
                            vector[5+i] = char(w)
                    return (ker*vector) % 7 == zero(2, 1)
                active = [a for a in active if compatible(a)]
            assert not active
    print("Both exceptional shifts, both coset types and both sides excluded mod 7")


if __name__ == "__main__":
    print("SymPy", s.__version__, flush=True)
    first_order()
    zero_z()
    distinct()
    repeated(3, 4)
    repeated(0, 1)
    exceptional()
