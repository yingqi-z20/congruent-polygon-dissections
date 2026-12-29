"""Rational endpoint and quadrature checks for the two-target disk graph."""
from intervals import I, pi, vmax, sqrt, acos, require, check_pi

N = 3800
E = I('17.15')
R = sqrt(I('1.5'))
T = (1+R)/2
D = T-1
L = T + I('-0.000000000000001', '0.000000000000001')
eps = I(7)/N**2
M = 1+eps
BLO = I('.843')
BHI = I('.861')
QMIN = I('.1355') - I('1.8')/N
QMAX = I('.1357') + I('1.8')/N


def prob(r,e=0):
    """Uniform-angle probability of hitting [1-e,R+e]."""
    if r.hi == 0:
        return I(1)
    a, b = 1-e, R+e
    return (acos((r*r+L*L-b*b)/(2*r*L)) - acos((r*r+L*L-a*a)/(2*r*L)))/pi


def hb(r,s):
    # |s'²-s²| < 2e-6 for either perturbed end.
    off = vmax(0, abs(r*r+L*L-s*s)-I('.000002'))
    return sqrt(vmax(0, (r*L)**2 - off**2/4))


def weight_error(r):
    return BHI*hb(r,R) + I('.845')*hb(r,I(1)) + I('.017')*L*r + I('.093')


def b0(s,rad=1):
    return 1-acos((s*s+L*L-rad*rad)/(2*s*L))/(2*pi)


def check_initial():
    check_pi()
    require(D > '.11237' and D < '.11238' and L < '1.113')
    require(eps < '.00000049')
    # Arc counts, monotone in s for all relevant r near 1.
    require(b0(1-eps, M) - I('.5')/N > BLO)
    require(b0(R+eps, 1-eps) + I('.5')/N < BHI)
    require(b0(1+eps) < '.845' and b0(R+eps)-b0(1-eps) < '.017')
    require((M*M+L*L-(1-eps)**2)/(2*(1-eps)*L) < '.6')
    require(((R+eps)**2+L*L-(1-eps)**2)/(2*(R+eps)*L) < '.66')
    require(M / (2*pi*L*(1-eps)*sqrt(1-I('.66')**2)) < 1)
    require(I('.5') + I(7)/N < '.502')
    require(I('1.37')*(pi+pi**2/6) < 7)

    # Uniform monotone Riemann sums. No point-sampling assumption on a polygon.
    bins = 1024
    c_lo = c_hi = p_int = wr_int = I(0)
    for j in range(bins):
        l, r = I(j)/bins, I(j+1)/bins
        c_lo += (r*r-l*l)*(1-prob(l))/(2*pi)
        c_hi += (r*r-l*l)*(1-prob(r))/(2*pi)
        p_int += M*prob(M*l,eps)/bins
        wr_int += (M**2*(r*r-l*l)/(2*pi)
                   * (1-prob(M*r,-eps)+I(1)/N)*weight_error(M*r))
    require(c_lo > '.1355' and c_hi < '.1357')
    require(p_int < '.2824' and (1-eps)*prob(M,-eps) > '.080')
    require(wr_int < '.1794' and weight_error(M) < '1.8')
    require(hb(M,R) < '1.05')

    # Terms inside the P and Q inequalities, all expressed after multiplication by a.
    h_mean = M*M/(2*pi)+2*L*M/N
    require(h_mean < '.160')
    require((M+1+R+eps+4*(D+3*eps))*I(7)/(pi*N) < '.003')
    p_err = (I('1.05')*I('.92') + L*(I('.2824')-I('.08'))
             + I(7)/N + h_mean + I('.003'))
    require(p_err < '1.36')
    h_row = ((R+eps)**2-(1-eps)**2)/pi + 2*L*M/N
    q_const = (I('.502')*h_row + I(7)/(2*N)
               + 2*4*(1+R+2*eps)*I(7)/(pi*N))
    require(q_const < '.093')
    require(2*L*M*I('1.8')/N < '.0011')
    require(BHI/I('.1355')*(I('1.36')+I('.1805')/QMIN) < E)
    require(QMIN > '.13' and BLO/QMAX > '6.18')
    print('C in',c_lo,c_hi,'integral bounds',p_int,wr_int)
    print('a |P-C| <=',p_err,'constant in a |Q-C| <=',q_const)
    print('a |column error| <',E,'B/Q > 6.18')


def capacity(q):
    r = vmax(q,I('.113'))
    if q <= '.113':
        return I('.5')
    require(q > '.113' and q <= M)
    miss = vmax(0,1-prob(r,eps)-I(1)/N)
    return I('.5') + I('6.18')*L*q*miss


if __name__ == '__main__':
    check_initial()
