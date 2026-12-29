"""Outward bounds on constants and exact rational verification of (3) and (4).
Run with python3 -B long_check.py. No external packages needed.
"""
from fractions import Fraction
from core import I, require
from intervals import check_pi, pi, sin, cos, sqrt, asin, hypot


def q(x):
    return Fraction(str(x))


def geometry():
    check_pi()
    a = 32768
    h, D, h2 = I(.000192), I(.00776), I(.00487)
    R, ell, z = I(1.016), I(1.008), I(1)/32
    require(2*pi/a < h and 2*pi/I(.248) < 25.34 and (2*pi)**2/(I(.248)*a) < h2)
    require((sqrt(1+z)-1)/2 < D and 1/(2*(1+sqrt(1+z))) > .248)
    require(I(.01)/a/.248 < .00000124)
    require(1-.34*z-I(1.01)/(32*a) > .989 and (1-.34*z)/(2*pi) > .1574)
    require(1/(2*pi)+I(2.091)/a < .1593 and I(.1574)-I(2.091)/a > .157)
    require(4*I(.01)*(1+R+.000001)/pi < .026)
    require(1.01*z*(I(1.00001)/(2*pi)+I(2.018)/a)+9*z/a < .006)
    require(I(.05)+3*I(1.00001)*z/(2*pi*.82) < .07)
    r, s = I(1.000001), I(1.016001)
    require(sqrt((r*ell)**2-((r**2+ell**2-s**2)/2)**2) < .89)
    require(I(.89)+.07*ell+I(9)/a+2*z*(r**2/(2*pi)+2*ell*r/a)+.01*z*3.05/pi < .99)
    require(I(1.000002)*(2.04*r**3/3+.05*r**2/2)/pi < .2251)
    require((I(.99)+(I(.2251)+2*ell*r*2.091/a)/.157)/.1574 < 16)
    require(I(.99999)/(2*pi*ell*sqrt(R**2-ell**2/4))-I(2)/a > .1788)
    require(16+I(2)/.1788 < 27.2)
    require(I(.989)*(.999998-1.00001*z/(2*pi*.82*.1))/.1593 > 5.75)
    require(cos(.102)-cos(.524)-2*h > .1285 and sin(.102) > .1)
    beta = I(.2349,.2351)
    require(ell*h/.248 < .00079)
    require(I(.934)*sin(beta)/cos(beta) > .223 and I(.936)*sin(beta)/cos(beta) < .225)
    require(I(.936)/(2*sin(.36)*cos(beta)) < 1.37 and hypot(.936,.225) < .965)
    require(I(.934)*sin(.1249)/(2*sin(.782)) > .075)
    require(I(.686)*cos(.36)/sin(.36)*1.0001 < 1.9)
    require((R+.000001)/2+(D+.000001)/2 < .512)
    require(.512*D+1.017*h < .0042)
    for c, bound in ((.512,.005), (1.882,.018), (2.53,.1)):
        x = I(c)
        require((x**2*D+2*x*1.017*h+I(1.017)**2*h2)/1.99 < bound)
    require(2*sin(.782)+I(.965)/8 < 1.6)
    require(I(1.6)/sin(.710) < 2.46 and asin(I(1.00001)*2.46/20) < .125)
    require(sin(.125)*cos(.710)/(cos(.125)*sin(.710)) < .148)
    rho = 16*h
    require((2+rho)/(1-rho)*(2.46+10*h)*ell*h/.248 < .004)
    require(I(1.6)*ell*h*(1+rho)/.248 < .0013)
    require(hypot(.936,.225)+ell*h2/8 < .965)
    require(2*ell*sin(.502)+.98*D < .99999)
    require(I(.008)**2+2*ell*R*(1-cos(1.028)) < .99999)
    require(I(.015)+.686*D+h/2 < .021)
    require(I(1.008)*12.2+10+1.1 < 30)
    require(sin(.355)-.012 > .335 and sin(.230)-.012 > .21)
    den = (cos(.355)-cos(.870))*.852
    require((2+I(.149)/.335)/den < 10.1 and (1+I(.137)/.21)/den < 10.1)
    require(I(.011)+(4*h2+.16*h+.0016*D)/1.99 < .03)
    require(I(.009)-(2*h2+.04*h)*(1+z)/2 > .003)
    require(ell*h**2/.248 < .000001)
    print('geometry and initial-weight bounds OK')


def costs():
    h, slope = q(.000192), q(.512)
    rho = 16*h
    factor = 1600*q(1.6)*q(1.008)/(2*q(.934)*q(.223))
    require(factor*16**2*h**2*q(.223)/(q(.248)*3*slope) < q(.035))
    require(q(21.6)+q(.035)/(1-rho) < q(21.65))
    require(3*q(21.6)+q(.035)*(8/(1-2*rho)-1/(1-rho)) < q(65.4))
    require(4096/(1-2*rho)+1920/(1-rho) < 6200)
    require(6200*factor*16**7*q(6.284)**8/(q(.248)**2*32768**6) < q(.001))
    for lo,hi,dm,f0,caps in (
            (1,2,.00776,1.16,(8597,27872,10552)),
            (2,12,.000096,.341,(20596,10649,9221)),
            (12,25.34,.000016,.341,(39349,9501,8246))):
        D = q(dm)
        def C(f,c=30):
            return (2*q(f)+2*c*h)/(1-c*D)+q(.00001)
        # Upper bounds on M/W, integral(C)/W and C(S)/W.
        mw = 3*slope/q(.223)+q(2)/lo
        iw = slope*(slope*q(hi)/(1-30*D)+C(0))
        cw = 2*slope/(1-30*D)+C(0)/lo
        b1 = 2*h*q(27.2)/q(.1285)*(q(1.5)/q(.223)*iw+q(3.5)*cw+2*C(.225)/lo)
        b2 = 2*h*q(21.65)*mw/q(.1285)*(2*C(.341)+C(f0))
        b3 = 2*h*q(65.4)*mw*q(10.1)*C(.230,2)
        require(all(10000*x < y for x,y in zip((b1,b2,b3),caps)))
        require(sum(caps) <= 57100)
        print(lo, hi, ' '.join(f'{float(x):.8f}' for x in (b1,b2,b3,b1+b2+b3)))
    require(q(5.710)/q(5.75)+q(.002) < 1)


if __name__ == '__main__':
    geometry()
    costs()
