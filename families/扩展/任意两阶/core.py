"""Certified bounds for arbitrary rotation orders, disk inside ring."""
import sys
from functools import lru_cache
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent/'三倍与六倍'))
from intervals import I, pi, sqrt, cos, sin, asin, acos, require, hypot, vmax, vmin, raw, SCALE


def lo(x):
    return raw(x.lo, x.lo)


def hi(x):
    return raw(x.hi, x.hi)


def hull(x,y):
    return raw(x.lo, y.hi)


class Disk:
    """z = a/b ranges over an entire rational window, min order >= n."""
    def __init__(self,z,n,loss=7):
        require(n>=24000 and z>='.01' and z<=1)
        self.z,self.n=z,n
        self.R=R=sqrt(1+z)
        self.D=D=z/(2*(1+R))
        self.T=T=1+D
        self.L=L=T+I('-1e-15','1e-15')
        self.e=e=I(loss)/n**2
        self.h=h=2*pi/n
        self.M=M=1+e
        require(h<'.00027' and R<'1.415' and L<'1.208' and D>4*e)
        require(1+I(loss)/n<'1.01' and R*pi**2/2<loss)
        require(L*(R+e)<'1.72' and I('1.72')*(pi+pi**2/6)<9)
        require((D+2*e)**2<L**2-(1+e)**2 and (1-e)**2>L**2-(1-e)**2)
        require((1-e)**2+(1-e)**2>L**2)
        require(((R+e)**2+L**2-(1-e)**2)/(2*(R+e)*L)<'.78')
        require(M/(pi*L*(1-e)*sqrt(1-I('.78')**2))<1)
        require(2*(R+e)*e<'.000002')

        def b0(t):
            return 1-z*acos((t*t+D*(2+D)+I('-1e-14','1e-14'))/(2*t*L))/pi

        def hb(r,offset):
            diff=(-D*(T+R) if offset else D*(T+1))
            off=vmax(0,abs(r*r+diff)-I('.0000021'))
            return sqrt(vmax(0,(r*L)**2-off**2/4))

        delta=I('1.01')*z/n
        bh,bl=b0(R+e)+delta,b0(1-e)-delta
        bs=b0(1+e)
        cm,cb=b0(I(1))/(2*pi),b0(R)/(2*pi)
        z0=(I('1.01')*z*((1+2*e*(R+1)/z)/(2*pi)+2*L*M/n)
            +9*z/n+4*(1+R+2*e)*loss/(pi*z*n))

        def err(r):
            return bh*hb(r,1)+bs*hb(r,0)+(bh-bl)*L*r+z0

        zm=err(M)
        qm=cm-zm/n
        require(qm>'.105' and bl>'.66' and bh<1)
        self.cap=bl/(cb+zm/n)
        bins=128
        dr=M/bins
        ip=iz=I(0)
        for j in range(bins):
            l,r=dr*j,dr*(j+1)
            ip+=dr*(self.prob(l,e) if j else I(1))
            iz+=(r*r-l*l)/(2*pi)*(1-self.prob(r,-e)+2*z/n)*err(r)
        pm=self.prob(M,-e)
        p1=(hb(M,1)*(1-pm)+L*(ip-(1-e)*pm)+9*I(1)/n+
            2*z*(M*M/(2*pi)+2*L*M/n)+(M+1+R+e+4*(D+3*e))*loss/(pi*n))
        self.E=hi(bh/cm*(p1+(iz+2*L*M*zm/n)/qm))
        require(n*pm/z>4 and n*(1-bh)/z>2)
        require(self.E<26)
        require(I('2.02')*I('2.12')*(1+R+2*e)/cos(h/2)+I('.01')<11)
        require(I('1.06')*I('.0002')*(1+R)<I('.06')*z)
        require(100*I(1)/n+e<D)
        self.osc=hi(34+36*z+2/I('.105')*(3*z+I('1.21')*(11+13*z)))

    def prob(self,r,f):
        # Avoid the cancellation of two radii using L^2 - (R+f)^2.
        err=I('-1e-15','1e-15')
        L=self.L
        u=2*r*L
        x=acos((r*r-(self.D+f+err)*(L+self.R+f))/u)
        y=acos((r*r+(self.D+f+err)*(L+1-f))/u)
        return vmin(1,vmax(0,(x-y)/pi))

    @lru_cache(maxsize=50000)
    def capacity(self,q_key):
        q=raw(q_key,q_key)
        if not q>self.D+I('.0001'):
            return lo(self.z)
        inc=self.cap*self.L*q*vmax(0,1-self.prob(q,self.e)-2*self.z/self.n)
        return lo(self.z+inc)



class Rim(Disk):
    """The outer polygon belongs to the large orbit. Its very thin rim
    remains a source and splits its unit mass uniformly over all targets."""
    def __init__(self,z,n):
        super().__init__(z,n,24)
        R,e,L=self.R,self.e,self.L
        require(R**2<(1-e)**2+L**2)
        den=(1-2*e*(1+R)/z)/(2*pi*L*sqrt(R**2-L**2/4))-2/I(n)
        require(den>I('.08'))
        self.base_E=self.E
        self.E=hi(self.E+2/den)
        require(self.E<45)
        self.osc=hi(self.osc+38*z+1)
