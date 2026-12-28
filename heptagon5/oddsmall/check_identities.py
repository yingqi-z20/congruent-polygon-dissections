"""可选复核。用 SymPy 有理函数算术检查 more.zh.md 第四、五节和 positive.zh.md 第五节的恒等式。"""

from math import factorial
from sympy import Matrix, Poly, cancel, diag, symbols

if not __debug__:
    raise RuntimeError("请启用 Python 断言")


def check_kernel():
    x, y = symbols("x y")
    for eps in (1, -1):
        m = eps*diag(x, y, y/x, 1/x, 1/y, x/y)
        for j in range(6):
            m[j, (j+1) % 6] = m[j, (j-1) % 6] = 1
        w = Matrix([x-y**2, eps*(y-x**2), x*(x*y-1), eps*x*(x-y**2),
                    y*(y-x**2), eps*y*(x*y-1)])
        assert all(cancel(v) == 0 for v in m*w)
        assert cancel(m[1:, 1:].det()+eps*(x-y**2)**2/(x*y)**2) == 0


def check_mixed():
    # E 和 b 分别代表 e 和 a 的共轭。c 为实，D 和 d 互为共轭。
    Z, u, e, E, a, b, c = symbols("Z u e E a b c")
    D, d = c+(e-E)/2, c-(e-E)/2

    def T(j, p=0, q=0):
        h = {-1: 2, 0: 1, 1: -1}[j]
        z = Z*u**j
        matrix = Matrix([
            [h*D**p*d**q+z*a**p*b**q, (d+E)**p*(D+e)**q+b**p*a**q/z],
            [(D+e)**p*(d+E)**q+z*a**p*b**q, h*d**p*D**q+b**p*a**q/z]
        ])
        return matrix/(factorial(p)*factorial(q))

    L = Matrix([[1, -1]])
    P = L*(T(0, 0, 2)-T(-1, 0, 1)*T(-1).inv()*T(0, 0, 1))
    assert cancel(P[0]+3*E**2/2) == 0 and cancel(P[1]-3*e**2/2) == 0
    H = L*(T(0, 1, 1)-T(-1, 1, 0)*T(-1).inv()*T(0, 0, 1)
           -T(1, 0, 1)*T(1).inv()*T(0, 1, 0))
    F = (E**3-E**2*e-E*e**2-2*E**2*b*u
         +Z*u*(-2*E**3-2*e**3+E**2*e+E*e**2-2*c*(E**2+e**2))
         +Z**2*u*((e**3-E**2*e-E*e**2)*u-2*a*e**2))
    assert cancel(H[0]*e**2+H[1]*E**2-3*(e-E)*F/(2*(1+Z**2*u**2))) == 0

    r, w, gamma = symbols("r w gamma")
    substitution = {E: r*e, a: e*u*(1-r**2-r)/2, b: e*(r**3-r**2-r)/(2*u*r**2),
                    c: e*(-2*(r**3+1)+r**2+r)/(2*(r**2+1))}
    assert cancel(F.subs(substitution)) == 0
    g = 3*(r-1)**2/(r**2+1)
    R = (r*w**2+gamma*w+1/r)/(w**2+1)
    S = ((w/u**4)**2/r+gamma*w/u**4+r)/((w/u**4)**2+1)
    for j in (0, 1):
        ratio = R.subs({w: Z*u, gamma: g})
        assert cancel((H[j]-ratio*P[j]).subs(substitution)) == 0
    A = (w**2+1)*((w/u**4)**2+1)
    B = Poly(cancel(A*(R*S-1)), w)
    assert B.degree() <= 3 and B.nth(0) == 0
    assert cancel(B.nth(1)-gamma*(r+1/(r*u**4))) == 0
    C = cancel(B.nth(2)).expand().subs(u**-4, -r**2)
    assert cancel(C+r**2*((r-1/r)**2+gamma**2)) == 0
    final = (((r-1/r)**2+g**2)*r**2*(r**2+1)**2/(r-1)**2)
    assert cancel(final-(r**6+2*r**5+12*r**4-14*r**3+12*r**2+2*r+1)) == 0


def check_six_sectors():
    U, V, Z, g = symbols("U V Z g")
    A, a, B, b = symbols("A a B b")
    involution = {U: 1/U, V: 1/V, A: a, B: b, a: A, b: B}
    C = Z+g*U/V
    first = V*C-A-b/U-a/V
    second = U*A+V*B-g/V-C.xreplace(involution)/U+b
    E = Matrix([first, second, first.xreplace(involution), second.xreplace(involution)])
    D = U**4+U**2*V**2+V**4
    det = E.jacobian([A, B, a, b]).det()
    assert cancel((det*U**2*V**2/D)**2-1) == 0
    f = g*(1/(U*V)-U)+Z*(U**2+V**2-U**4*V)/D
    h = g/U**2+Z*(U**4+V**4-U**2*V**5)/(U*V*D)
    solution = {A: f, B: h, a: f.xreplace(involution), b: h.xreplace(involution)}
    assert all(cancel(e.xreplace(solution)) == 0 for e in E)


if __name__ == "__main__":
    check_kernel()
    check_mixed()
    check_six_sectors()
    print("identities verified")
