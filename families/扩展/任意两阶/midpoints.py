"""A tighter certificate using whole-step midpoints and paired samples."""
from geometry import (I, hi, lo, hull, require, sn, cs, Profile, S0, vmax, vmin)


class Tight(Profile):
    def __init__(self,d,par):
        super().__init__(d,par)
        # The thin outside strip adds mass but never removes it. Pair the
        # displacement sample with its opposite except in the entry and tail.
        base=getattr(d,'base_E',d.E)
        self.total=hi((base+d.E)*self.m/(2*self.length)+self.v/(1-self.rho))

    def grid_strips(self):
        H,B,*_=self.par
        L,h,z=self.disk.L,self.disk.h,self.disk.z
        th=I(H)/1000+I(-1,1)*h/2
        bt=I(B)/1000+I(-1,1)*h/2
        p0=hi(self.W*(1+self.rho))
        A,C,d=self.A,self.C,self.b
        # Distance-weighted half widths in the moving lattice basis.
        tiny=hi(p0/sn(2*bt))
        for sig in (-1,1):
            m=I(H+sig*B)/1000+I(-2,2)*h
            # The main arc can move its middle direction by half a cell.
            for orient in (-1,1):
                for eps in (-1,1):
                    for main in (False,True):
                        r=self.delta if not main else hull(I(0),self.delta/2+h*z/4)
                        require(r<'.18' and m+r<1 and m-r>I('-.19'))
                        t=r*orient
                        phi=m+eps*t
                        # Exact centre of the signed strip at zero midpoint.
                        middle=L*(sn(m)*cs(abs(t))+sn(t)*(
                            # cos(2theta+eps*t) is allowed to pass pi/2.
                            cosine(2*th+eps*t)+eps*(cs(m)-cs(abs(t)))))
                        shift=I(-1,1)*h/2 if main else I(0)
                        sx=abs(sn(th+eps*t+shift))
                        sy=abs(sn(th+2*sig*bt+eps*t+shift))
                        if main:
                            charges=[(p0+d*(I('.6252')*sx+sy/2),self.total)]
                        else:
                            charges=[
                                ((self.x0-A/2)*abs(sn(phi))+C/2*cs(abs(phi)),2*self.b1),
                                (p0+d*(I('.2502')*sx+sy/2),self.total),
                                (p0+sx*vmin(tiny,I('.2502')*d)+sy*d/2,
                                 I('.501')*self.total)]
                        for spread,price in charges:
                            for x in (middle,-middle):
                                if (x+spread).hi>=0:
                                    yield max(0,(x-spread).lo),(x+spread).hi,hi(price/2)


def cosine(a):
    require(0<=a and a<2)
    half=cs(a/2)
    return 2*half**2-1
