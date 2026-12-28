"""Rational checks of selected constants and worst-case roundoff bounds.

No evaluator, compiler, or log from the geometric searches is imported.
These checks prove inequalities for the stated parameter ranges. Checking
that each caller uses the corresponding ranges is a separate obligation.
"""
from fractions import Fraction as Q
from math import factorial


def require(p, name):
    if not p:
        raise ArithmeticError(name)


def atan_pair(d):
    x = sum(Q((-1)**k, (2*k+1)*d**(2*k+1)) for k in range(18))
    return x, x+Q(1,37*d**37)


# tan(4 atan(1/5)) = 120/119, tan(4 atan(1/5)-atan(1/239))=1.
# The difference is in (0,1), hence pi/4.
a, b = atan_pair(5)
c, d = atan_pair(239)
lo, hi = 16*a-4*d, 16*b-4*c
p0 = 3141592653589793
dp = Q(3,10**16)
require(3 < Q(p0,10**15) < lo < hi < Q(p0,10**15)+dp < Q(22,7),'pi')
require(hi < Q(314159265359,10**11) < lo+Q(1,10**12),'pi for slope')
require(hi/3 < Q(105,100) and hi < Q(315,100) and 2*hi/11 < Q(4,7),'radians')
print('Machin bounds: pi0 < pi < pi0 + 3e-16; 0 < slope_pi - pi < 1e-12')


def ceil(x):
    return -(-x//1)


def fixed_point(name, m, u, numerator_limit, bits):
    """x=floor(M p0 t)/M, y=floor(M x^2)/M, with 0<=t<=1/2.

    numerator_limit already includes the factor before p0 in the
    multiplication, e.g. 2*j for mixed/test.hpp.
    """
    M, U = 1<<m, 1<<u
    R = Q(1571,1000)
    require(hi/2 < R and R**2 < Q(247,100), 'folding')
    require(p0*numerator_limit*M < 2**bits, name+' angle product')
    ex = 1 + dp*M/2
    ey = 1 + 2*R*ex
    require(ex < 2 and ey < 8, name+' angle')
    e = total = largest = 0
    for k in range(1,11):
        den = (2*k-1)*(2*k)
        bound = R**(2*k-2)/factorial(2*k-2)
        e = 1+(R*R*e+bound*ey)/den
        total += e
        largest = max(largest,e)
    require(largest < 5, name+' summand')
    final = 1 + U*(total/M+R**22/factorial(22))
    require(final < 2, name+' final conversion')
    # Absolute sum of unrounded terms plus the roundoff bound.
    require(M*sum(R**(2*k)/factorial(2*k) for k in range(11))+total < 3*M < 2**63,
            name+' sum')
    require(3*M*3*M < 2**127, name+' internal multiplication')
    print(f'{name:9s} m={m} u={u} max term error <= {ceil(largest*10000)}/10000 M-units'
          f'  final <= {ceil(final*10000)}/10000 U-units  numerator < 2^{bits}')


for params in (
        ('rot',41,31,3*47,115),
        ('h3',40,30,3*50*2**23,122),
        ('offset',40,30,3*40*2**22,124),
        ('ap',40,30,12000*2**23//4,127),
        ('chord',39,22,11*(3<<29)//2,127),
        ('negative',39,26,11*(69<<24)//2,126),
        ('mixed',40,27,11*2**20//2,127)):
    fixed_point(*params)


def cos_bounds(s):
    """Bounds on cos(pi*s/11).  Use two consecutive Taylor sums.
    The tail decreases after the quadratic term. Round outwards to 1e-18.
    """
    q = Q(s,11)
    require(0 <= q <= Q(1,2),'quadrant')
    x = lo*q
    y = sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(13))
    err = x**26/factorial(26) + (hi-lo)*q
    t = 10**18
    return Q(((y-err)*t)//1,t),Q(ceil((y+err)*t),t)


def sin_bounds(s):
    return cos_bounds(Q(11,2)-s)


def margin(label, value):
    n = value*10**9//1
    require(n>0,label)
    print(f'{label:30s} margin >= {n} * 10^-9')


H, H1 = cos_bounds(1)
C3, C31 = cos_bounds(3)
C4, C41 = cos_bounds(4)
S3 = sin_bounds(3)[0]
S4 = sin_bounds(4)[0]
margin('tiny lower on c',sin_bounds(Q(31,32))[0]/sin_bounds(Q(95,32))[1]-Q(9,25))
margin('tiny upper on c',Q(9,25)-H1*(1-S3)/C3)
margin('C3^2 - C4',C3*C3-C41)
margin('S4 - (1-c0)',S4-Q(89,100))
margin('S4^2 - |p1-c0|^2',S4**2-1-Q(11,100)**2+Q(22,100)*cos_bounds(2)[0])
margin('S4 - (H-c0*C3)',S4-H1+Q(11,100)*C3)
margin('forbidden band 11/8..13/8',(89*cos_bounds(Q(1,4))[0]+11*C3)/100-H1)
margin('sin(5pi/66)^2 - 1/32',sin_bounds(Q(5,6))[0]**2-Q(1,32))
for d,bound in [(2,2),(3,1),(4,Q(1,2))]:
    margin(f'radial bound d={d}',bound-cos_bounds(d)[1]/sin_bounds(d)[0])

# In Theorem 37, d<7/10 implies min(a,b)<7/20. The ratio
# sin((1-x)pi/11) / sin((2-x)pi/11) decreases in x.
margin('shift C3 < 2/3',Q(2,3)-C31)
margin('negative S3 > 3/4',S3-Q(3,4))
margin('negative small-angle gap',sin_bounds(1-Q(18,256))[0]-Q(1,4))
margin('chord z > 2/5',sin_bounds(Q(13,20))[0]/sin_bounds(Q(33,20))[1]-Q(2,5))
margin('chord arg < 0.45', Q(45,100)-sin_bounds(2)[1]/(cos_bounds(2)[0]+Q(2,5)))
margin('chord 0.45 < 23pi/132',23*lo/132-Q(45,100))


def arithmetic():
    U, H = 2**30, 2**23
    for name,terms,power,total,second,radians in (
            ('h3',72,12,900,2**14,Q(263,1000)),
            ('ap',29,8,256,1728,1)):
        require(terms*power*(U+2) < total*U, name+' derivative')
        require(2*terms*(1+power*radians) < 2048, name+' slack')
        require(total*U*H < 2**63, name+' value')
        require((4*total+second)*U*H**3 < 2**116, name+' quadratic')
    H = 2**22
    # The box and its trial boxes are contained in [-3,3]^4.
    terms = 36*3
    require(terms*9*(U+2)<1000*U and 1000*U*H < 2**63, 'offset derivative')
    require(ceil(Q(315*H,800)) < Q(2*H,5),'offset radius')
    require(218+1944*Q(2,5)<1000,'offset table')
    pi_error = Q(1000*U,8*10**12)
    require(pi_error<1 and 1000*H+H+H+2 < 2048*H,'offset extra slack')
    require(1000*U*H*(H//8)*314159265359 < 2**124,'offset slope product')
    require(terms*9**2*U*H**3 < 2**124,'offset quadratic')
    # Two-list case: |delta|+r5 <= H/16, h/H <= .2.
    # Bound the affine intercept and the total span by 1024 U H and 512 U H respectively.
    require(ceil(Q(315*H,1600)) < H*Q(1,5),'offset dual radius')
    require(terms*(U+2)+2048+(Q(315,1600)+Q(1,5))*1000*U
            +Q(terms*9**2,50)*U+1 < 1024*U,'offset dual intercept')
    require(terms*(U+2)+Q(315,1600)*1000*U+1 < 512*U,'offset dual span')
    require(1024*U*H<2**63 and 2*(512*U*H)*(1024*U*H)<2**127,
            'offset dual products')
    require(24*(32*2**22)**4 < 2**127,'chord determinant')
    require(7*2**41*64*2**26*7 < 2**127,'negative dual')
    U, W = 2**27, 2**26
    require(320*U**2 < 2**63,'mixed minor')
    denom = 6*(4*U)**3
    require(denom*(40+4*(1+3+3))*U < 2**124,'mixed exact dot')
    require(3*denom*W < 2**127 and (40+4*(1+3+3))*W*U < 2**63,
            'mixed approximate points')
    # Mixed: projection of a vertex in X sent back to X, and of a
    # dyadic interpolation of two endpoints in the extension.
    for interpolation in (0,1):
        p = 2*(6+6+1+1)+interpolation
        derivative = 2*(6+1)+interpolation
        trunc = 1+3+3+1+1+1
        require(p < 64 and p+derivative+trunc <= p+derivative+11 < 128,
                'projection slack')
    print('Selected integer ranges and safety margins verified.')


if __name__ == '__main__':
    arithmetic()
