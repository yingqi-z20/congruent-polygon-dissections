"""All length, angle, and path checks for one rhombus and a range of ratios."""
from core import (I, pi, vmax, vmin, lo, hi, hull, sqrt, cos, sin, asin, hypot,
                  SCALE, raw, require, lru_cache)
U=I('1.5')
O=I('1e-15')
S0=I('0.0001')


@lru_cache(maxsize=10000)
def trig_point(x):
    angle=raw(x,x)
    return cos(angle),sin(angle)


def sn(x):
    require(abs(x)<1.5)
    return hull(trig_point(x.lo)[1],trig_point(x.hi)[1])


def cs(x):
    require(x>=0 and x<1.5)
    return hull(trig_point(x.hi)[0],trig_point(x.lo)[0])


@lru_cache(maxsize=1000)
def high_data(sl,sh,J,K):
    l,r=I(sl)/1000,I(sh)/1000
    require(I('.33')<=l and l<r and r<I('.75'))
    require(3<=J<=10 and 3<=K<=8)
    # Worst rounding radius after two four-edge paths.
    require(2*J<2*K*U*I('.99999'))
    cmax=hi(U/sn(2*l))
    phi=hi(asin(cmax*I('1.00001')/(2*J)))
    slope=hi(sn(phi)*cs(2*l)/(cs(phi)*sn(2*l)))
    require(l>phi and slope<1)
    return l,r,cmax,phi,slope


class Profile:
    def __init__(self,d,par):
        self.par=par
        self.disk=d
        H,B,F,sl,sh,J,K=par
        self.key=(sl,sh,J,K)
        L,h,z,D,e,R=d.L,d.h,d.z,d.D,d.e,d.R
        alpha=I(H)/1000
        beta=I(B)/1000
        F=I(F)/1000
        require(I('.10')<=beta and beta<I('.5') and beta<alpha and alpha<I('.84'))
        require(I('.49')<F and F<I('.80'))
        th=alpha+I(-1,1)*h/2
        bt=beta+I(-1,1)*h/2
        # delta is ONE HALF of the signed angle of the first displacement.
        delta=asin(F*D/(4*L*sn(th)*cs(bt)))+I(-1,1)*h*z/4
        require(h*z<delta and delta<'.18')
        self.delta=delta
        A=F*D+I(-1,1)*L*h*z*sn(th)*cs(bt)
        C=A*sn(bt)/cs(bt)
        b=A/cs(bt)
        c=2*L*sn(delta)
        self.A,self.C,self.c,self.b=A,C,c,b
        require(A>0 and C>0 and hi(C)<lo(A))
        require(2*sn(th)+b/(2*L*z)<U)
        length=lo(d.n*C/(pi*(R+e))-2)
        require(length>3)
        self.length=length
        x0=hi(D+2*e+C**2/I('1.99'))
        require(x0<2*A)
        self.x0=x0
        self.m=3 if x0+D+2*e<3*A else 4
        l,r,cmax,phi,slope=high_data(*self.key)
        self.phi=phi
        self.slope=slope
        W=hi(U*L*h*z)
        rho=hi(2*(K+1)*h)
        require(rho<'.005' and W*rho<'1e-5' and W*rho<h/10)
        require(J*h*z<'.004' and K*h<'.004')
        P=hi((2+rho)/(1-rho)*(cmax+J*h)*L*h*z)
        self.P,self.W,self.rho=P,W,rho
        require(W*rho/(b*sn(2*bt))<S0)
        p0=hi(W*(1+rho))
        X=hi(I('1.251')*A+p0)
        Y=hi(I('1.251')*C+p0)
        self.X,self.Y=X,Y
        # Both halves of a main step advance horizontally. Each half of an
        # entry step clears the boundary even with the sloping angular cut.
        require(th-bt-h>0 and th+bt+delta+h<1)
        require(c*sn(th-bt)>2*e+(C+c)**2/I('1.99')+C**2/I('1.99'))
        require(D-e>X+O and hypot(L+X,Y+c)<R-e)
        xmax,ymax=vmax(X,D+2*e),vmax(Y,C)
        ang=th+bt+delta+h
        require(hypot(L*(1-cs(ang))+xmax,L*sn(ang)+ymax)<1-e)
        # x need not be nonnegative. Check a negative x of magnitude x0 too.
        require(x0<1-e and x0**2+(L*sn(ang)+ymax)**2<(1-e)**2)
        # Endpoints and intermediate targets of every refinement word. For
        # arbitrarily deep rotations, carry the offset to a rotated centre.
        tank=hi(A+P+L*h/2)
        require(tank+J*L*h*z+O<D-e)
        last=r+phi+(K+1)*h+J*h*z/2
        require(last<1 and 2*L*sn(last/2)+tank<1-e)
        require(l-phi-(K+1)*h-J*h*z/2>0)
        v=hi((d.osc*(1+2/length)+100/length)*W*rho/(2*A*C))
        self.b1=hi(d.E/length)
        self.b2=self.m*self.b1
        self.v=v
        self.total=hi(self.b2+v/(1-rho))
        self.tail=hi(16*v*rho*(4/(1-2*rho)-1/(1-rho)))

    def grid_strips(self):
        H,B,*_=self.par
        L,h,z=self.disk.L,self.disk.h,self.disk.z
        # Each strip is a signed distance interval for a positive angle.
        # Include the other sign, then average the full chart and its mirror.
        for m in (I(H-B)/1000,I(H+B)/1000):
            t=m+I(-2,2)*h
            for role,X,Y,w in ((0,self.x0,hi(self.C),2*self.b1),
                               (1,self.X,self.Y,I('1.501')*self.total),
                               (2,self.X,self.Y,self.total)):
                r=self.delta if role!=2 else hull(I(0),self.delta/2+h*z/4)
                require(r<'.18' and t+r<1 and t-r>I('-.19'))
                require(X<'.25' and Y<'.12')
                for orient in (-1,1):
                    u=r*orient
                    # A source is y - v. In the second direction in the
                    # same row, the signed distance gains L sin(2u).
                    for side in (-1,1):
                        def centre(phi,dlt):
                            ang=phi+side*dlt
                            a=L*sn(ang)
                            if side<0:
                                a+=L*sn(2*dlt)
                            spread=X*abs(sn(ang))+Y*cs(abs(ang))
                            return a-spread,a+spread
                        left=centre(lo(t),lo(u))[0]
                        right=centre(hi(t),hi(u))[1]
                        # Both inequalities measure closed strips. Trimming at
                        # zero preserves possible reversals of the signed distance.
                        for x,y in ((left,right),(-right,-left)):
                            if y.hi>=0:
                                yield max(0,x.lo),y.hi,hi(w/2)
