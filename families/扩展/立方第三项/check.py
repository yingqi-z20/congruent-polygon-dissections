"""Local checks for the third-order draft. Python 3.10+, standard library only.
Rational enclosures use only integer arithmetic. Other checks are diagnostics.
"""
from fractions import Fraction as Q
from math import atan, cos, fsum, isqrt, pi, sin, sqrt


class I:
    def __init__(self, lo, hi=None):
        self.l = Q(lo)
        self.r = self.l if hi is None else Q(hi)
        assert self.l <= self.r

    def __neg__(self):
        return I(-self.r, -self.l)

    def __add__(self, y):
        y = interval(y)
        return I(self.l + y.l, self.r + y.r)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        y = interval(y)
        p = [a * b for a in (self.l, self.r) for b in (y.l, y.r)]
        return I(min(p), max(p))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = interval(y)
        assert y.l > 0
        return self * I(1 / y.r, 1 / y.l)

    def __rtruediv__(self, y):
        return interval(y) / self

    def root(self):
        assert self.l >= 0
        m = 10**38
        return I(Q(isqrt(int(self.l*m*m)), m), Q(1 + isqrt(int(self.r*m*m)), m))

    def prefix(self, n):
        m = 10**n
        l, r = self.l*m, self.r*m
        assert l // 1 == r // 1
        return str(l // 1 // m) + "." + str(l // 1 % m).zfill(n)


def interval(y):
    return y if isinstance(y, I) else I(y)


def arc(q):
    # atan(1/q) bracketed by two consecutive alternating partial sums
    s = sum(Q((-1)**j, (2*j+1) * q**(2*j+1)) for j in range(32))
    return I(s, s + Q(1, 65 * q**65))


def exact():
    p = 16*arc(5) - 4*arc(239)
    assert p.prefix(12) == "3.141592653589"
    k = p*p/2
    r = I(3).root()
    h0 = k*k/2*(2*p-7*r/2)
    h1 = 8*k*k*(1/r - p/6)
    a = (2*h0/p).root()
    h = h1/(2*a*k)
    gamma = a*p/k
    assert gamma.prefix(10) == "0.8332559497"
    assert h.prefix(10) == "0.8106287027"
    print("rational prefixes:", "gamma", gamma.prefix(16), "h", h.prefix(16))
    for d in (1, 2):
        t = p*r/2*(1 if d == 1 else 1 + 1/I(2).root())
        c = h*h + t - (3-d)*a*a/(6*k)
        assert c.prefix(10) == ("3.2620986937" if d == 1 else "5.2437830621")
        print("d", d, "c", c.prefix(16), "shift", "-" + (c/2-gamma*gamma/4).prefix(16))


def integrate(f, n=4000):
    return (f(0)+f(1)+fsum((4 if j%2 else 2)*f(j/n) for j in range(1, n)))/(3*n)


def close(x, y, tol=1e-10):
    assert abs(x-y) < tol, (x, y)


def D(u):
    return sqrt(u/(4-u))


K = pi*pi/2
H = K*K / 2 * integrate(lambda x: 2*x**3*D(x*x))
H1 = K*K / 2 * integrate(lambda x: 16*x*x/(4-x*x)**1.5)
lam = sqrt(2*pi*H)
gamma, a = lam/K, lam/pi
h = H1/(2*a*K)


def dual():
    R = D(1)

    def P(v):
        return K/2*(v+R+4*(abs(v)-atan(abs(v))-R+atan(R)))

    def A(w):
        p = 2*w/K-1
        v = (1 if p >= 0 else -1) * D(abs(p))
        return v*w-P(v)

    S = integrate(lambda x: 2*x*(P(D(x*x))+P(-D(x*x))))
    area = K/2*integrate(lambda x: 2*x*(A(K*(1-x*x)/2)+A(K*(1+x*x)/2)))
    close(area+K*S/2, H)
    close(A(0)+S/2, 2*H/K)
    close(H, K*K/2*(2*pi-7*sqrt(3)/2))
    close(H1, 8*K*K*(1/sqrt(3)-pi/6))
    for d in (1, 2):
        def b(p):
            f = (lam*p-pi*p*p/2)/H
            fp = (lam-pi*p)/H
            return (3-d)*p*p/2 + 2*pi*H/K*(f+p*fp)-h*H1*fp

        T = pi*sqrt(3)/2*(1 if d == 1 else 1+sqrt(.5))
        lower = integrate(lambda x: b(a*x)) - K*(T-h*h)
        upper = (3-d)*a*a/6 + pi*A(0) + lam*S/(2*a) - K*T + K*h*h-h*H1/a
        close(lower, upper)
        close(gamma*gamma-upper/K, 3.262098693739 if d == 1 else 5.243783062125)
        print(f"d {d}: integrated B from upper {upper:.12f}, from lower {lower:.12f}")


def phase():
    # Vary the shape of the implicit z -> w map. Use a linear odd part
    # O(z)=2z/K-1 and f(p)=sin(p). Compare its exact integral on z with
    # the claimed second-order Taylor polynomial. p stays away from zero.
    M = K*K/6
    worst = 0
    for p in (-.9, -.37, .15, .76):
        for s in (-1, 1):
            for t in (.05, .44, 1.03):
                for delta in (.01, .005, .0025):
                    def integrand(x):
                        w, z = K*x, K*x
                        for _ in range(9):
                            v = p + s*delta*t*w
                            q = pi*delta*abs(v) - (delta*v)**2/2
                            w = z + (1-x)*q
                        qp = pi*delta*(1 if v > 0 else -1) - delta**2*v
                        jac = (1-q/K)/(1-(1-x)*qp*s*delta*t)
                        return -s*sin(v)*(2*x-1)*K*jac

                    actual = integrate(integrand, 200)
                    term = 2*pi/K*t*M*((1 if p>0 else -1)*sin(p) + abs(p)*cos(p))
                    approx = -delta*t*M*cos(p) + delta**2*(term+s*t*t*K*M*sin(p)/2)
                    worst = max(worst, abs(actual-approx)/delta**3)
    assert worst < 140, worst
    print(f"72 implicit substitutions: largest |error|/delta^3 = {worst:.6g}")


def angular():
    # A trigonometric sum of both grids, without the cutoff, tuned to a
    # nonzero offset. Check the last-cell correction at finite n.
    for d in (1, 2):
        q = .25 if d == 1 else (1-1/sqrt(2))/4
        margin = .018
        predicted = pi*sqrt(3)*(1-2*q-2*margin)
        errs = []
        for n in (1000, 10000, 100000, 1000000):
            step = 2*pi/n
            from math import acos, floor
            x = floor(acos((1-h/sqrt(n))/2)/step) + q + margin
            t = 2*cos(step*x)
            total = 0.
            for r in (q, 1-q):
                count = floor(x-r) + 1
                total += step*t*sin(count*step/2)*sin((r+(count-1)/2)*step)/sin(step/2)
            gain = n*(total-1+(1-t)**2)
            errs.append(abs(gain-predicted))
        assert errs[-1] < .01 and errs[-1] < .1*errs[0], errs
        print(f"d {d}: last cell |error|", *(f"{x:.5g}" for x in errs))


if __name__ == "__main__":
    exact()
    dual()
    phase()
    angular()
