"""Bounds for a disk with u target layers. All real computations use intervals."""
from functools import lru_cache
from pathlib import Path
import sys

sys.path.append(str(Path(__file__).resolve().parent.parent/'三倍与六倍'))
from intervals import I, pi, vmax, vmin, sqrt, acos, require, cos


class Ring:
    def __init__(self, u, n):
        require(type(u) is int and type(n) is int and u >= 3 and n >= 3800)
        R = sqrt(1+I(1)/u)
        D = (R-1)/2
        L = D+1+I('-1e-15', '1e-15')
        e = I(7)/n**2
        M = 1+e
        self.u, self.n = u, n
        self.R, self.D, self.T = R,D,D+1
        self.L, self.e, self.M = L,e,M
        self.h = h = 2*pi/n
        require(L < '1.078' and R < '1.155' and e < '.00000049')
        require(D > 4*e)
        require(I('1.37')*(pi+pi**2/6) < 7)
        require(1+I(7)/n < '1.01')
        require(M*M > L*L-(1+e)**2 and (1-e)**2 > L*L-(1-e)**2)
        require((D+2*e)**2 < L*L-(1+e)**2)
        require(((R+e)**2+L*L-(1-e)**2)/(2*(R+e)*L) < '.66')
        require(M/(pi*L*(1-e)*sqrt(1-I('.66')**2)) < 1)
        require(2*(R+e)*e < '.000002')

        def b0(s):
            return 1-acos((s*s+L*L-1)/(2*s*L))/(pi*u)

        def hb(r,s):
            off = vmax(0, abs(r*r+L*L-s*s)-I('.000002'))
            return sqrt(vmax(0,(r*L)**2-off**2/4))

        delta = I('1.01')/(u*n)
        bh, bl = b0(R+e)+delta,b0(1-e)-delta
        bs = b0(1+e)
        cmin = b0(I(1))/(2*pi)
        cmax = b0(R)/(2*pi)
        qconst = (I('1.01')/u*(u*((R+e)**2-(1-e)**2)/(2*pi)+2*L*M/n)
                  + I(7)/(u*n)+4*u*(1+R+2*e)*7/(pi*n))

        def z(r):
            return bh*hb(r,R)+bs*hb(r,1)+(bh-bl)*L*r+qconst

        dz = z(M)
        qmin = cmin-dz/n
        require(qmin > '.14' and bl > '.88')
        self.cap = bl/(cmax+dz/n)
        bins = 128
        dr = M/bins
        p_int = az_int = I(0)
        for j in range(bins):
            l, r = dr*j,dr*(j+1)
            p_int += dr*self.prob(l,e,j==0)
            az_int += (r*r-l*l)/(2*pi)*(1-self.prob(r,-e)+I(2)/(u*n))*z(r)
        weight = self.prob(M,-e)
        losses = (M+1+R+e+4*(D+3*e))*7/(pi*n)
        perr = (hb(M,R)*(1-weight)+L*(p_int-(1-e)*weight)
                +I(7)/n+I(2)/u*(M*M/(2*pi)+2*L*M/n)+losses)
        self.E = bh/cmin*(perr+(az_int+2*L*M*dz/n)/qmin)
        require(self.E < 20)
        # Angular counts. The row and column degrees must both be at least two.
        require(u*n*weight-2 > 2 and (1-bh)*u*n > 2)
        require(24*I(1)/n+e < D)

        # The perimeter and area comparisons in section 1.
        require(h/2 < '.001')
        require((I('.999')**2+L*L-I('1.001')**2)/(2*I('.999')*L) > cos(I('1.06')))
        require(I('2.02')*I('2.12')*(1+R+2*e)/cos(h/2)+I('.01') < '9.4')
        require(I('1.06')*((R+I('.0001'))**2-I('.9999')**2)*u < '1.12')
        self.osc = 29+I(32)/u+I(2)/I('.14')*(I('2.42')/u+I('1.08')*(I('9.4')+I(13)/u))

    def prob(self,r,e,zero=False):
        if zero:
            return I(1)
        t = r*r+self.L*self.L
        s = 2*r*self.L
        return (acos((t-(self.R+e)**2)/s) - acos((t-(1-e)**2)/s))/pi

    @lru_cache(maxsize=65536)
    def capacity(self,q):
        floor = I(1)/self.u
        if not q > self.D+I('.0001'):
            return floor
        miss = vmax(0,1-self.prob(q,self.e)-I(2)/(self.u*self.n))
        return floor+self.cap*self.L*q*miss


class Thin:
    """One envelope for every u >= u0 and a >= c*u."""
    def __init__(self,u0,c):
        require(type(u0) is int and u0 >= 64 and type(c) is int and c >= 144)
        n = c*u0
        self.n = n
        self.u = u0
        R = self.R = sqrt(1+I(1)/u0)
        D = self.D = (R-1)/2
        self.T = 1+D
        L = self.L = self.T+I('-1e-15','1e-15')
        e = self.e = I(7)/n**2
        M = self.M = 1+e
        self.h = 2*pi/n
        require(L < I('1.004') and R < I('1.008') and e < I('1e-7'))
        require(24*I(1)/n+e < D and D > 4*e)
        require(I('1.37')*(pi+pi**2/6) < 7)
        require(1+I(7)/n < I('1.01'))
        require(I('.999')**2 > L*L-I('.999')**2)
        require((M*M+L*L-(1-e)**2)/(2*(1-e)) < I('.66'))
        require(((R+e)**2+L*L-(1-e)**2)/(2*(R+e)) < I('.66'))
        require(M/(pi*(1-e)*sqrt(1-I('.66')**2)) < 1)
        require(2*(R+e)*e < I('.000002'))

        self.bl = bl = 1-I('.35')/u0
        require(acos(((1-e)**2+1-M*M)/(2*(1-e)*L))/pi+I(1)/n < I('.35'))
        cmin = bl/(2*pi)
        # u*(R^2-1) = 1 and u*e <= 7/(c*n).
        qconst = (I('1.01')/u0*((1+2*(1+R)*7/(c*I(n)))/(2*pi)+2*L*M/n)
                  + I(7)/(u0*n)+4*(1+R+2*e)*7/(pi*c))
        z1 = (2+I(1)/u0)*L
        dz = z1*M+qconst
        qmin = cmin-dz/n
        require(qmin > I('.14'))
        self.cap = bl/(I(1)/(2*pi)+dz/n)
        bins = 512
        dr = M/bins
        p_int = sum(dr*self.outer(dr*j,j==0) for j in range(bins))
        # For the endpoint contribution in P the determinant is increasing
        # in r,s through r=M,s=R+e.
        off = M*M+1-(R+e)**2-I('.000002')
        require(off > 0)
        hp = sqrt((M*L)**2-off**2/4)
        losses = (M+1+R+e+4*(D+3*e))*7/(pi*n)
        perr = (hp+L*p_int+I(7)/n+I(2)/u0*(M*M/(2*pi)+2*L*M/n)+losses)
        az_int = (1+I(2)/(u0*n))*(z1*M**3/3+qconst*M*M/2)/pi
        self.E = (perr+(az_int+2*L*M*dz/n)/qmin)/cmin
        require(self.E < 20)
        require(2*(R+1)*7/(c*n) < I('.02') and M*L < I('1.005'))
        require((I('.999')**2+1-I('1.001')**2)/(2*I('.999')*L) > cos(I('1.06')))
        require(I('2.02')*I('2.12')*(1+R+2*e)/cos(pi/n)+I('.01') < I('9.4'))
        require(I('1.06')*((R+I('.0001'))**2-I('.9999')**2) < I('.018'))
        self.osc = 29+I(32)/u0+I(2)/I('.14')*(I('.039')+I('1.08')*(I('9.4')+I(13)/u0))

    def outer(self,r,zero=False):
        if zero:
            return I(1)
        t = r*r+1
        f = self.e+self.D+I('1e-10')
        return (acos((t-(self.R+f)**2)/(2*r))-acos((t-(1-f)**2)/(2*r)))/pi

    @lru_cache(maxsize=65536)
    def capacity(self,q):
        # For the nonconstant charge, omit 1/u. The constant tail is
        # compared separately with 1/u >= 4*(D_actual/D)*D.
        require(q > I('.04'))
        return self.cap*q*(1-self.outer(q)-I(2)/(self.u*self.n))
