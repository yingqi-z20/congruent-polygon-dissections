"""Exact affine identities and bounds for the two-step order-three test."""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'oddsmall'))
from verify_constants import check_pi, alternating

if not __debug__:
    raise RuntimeError('assertions required')


# Polynomials over Z in (w,g,g^-1), times one of (B,c,R,conj R,1).
# w^2=-1-w. No evaluation at numerical angles is used.
class L(dict):
    def __add__(x,y):
        if type(y)==int:
            y=L({(0,0,''):y})
        z=L(x)
        for k,v in y.items():
            z[k]=z.get(k,0)+v
        return L({k:v for k,v in z.items() if v})
    __radd__=__add__

    def __neg__(x):
        return L({k:-v for k,v in x.items()})

    def __sub__(x,y):
        return x+(-y)

    def __rsub__(x,y):
        return -x+y

    def __mul__(x,y):
        z=L()
        for (a,b,c),p in x.items():
            for (d,e,f),q in y.items():
                assert not (c and f)
                r=(a+d)%3
                for j,v in ([(0,-1),(1,-1)] if r==2 else [(r,1)]):
                    z+=L({(j,b+e,c+f):p*q*v})
        return z


def check_formulas():
    w=L({(1,0,''):1})
    g=L({(0,1,''):1})
    G=L({(0,-1,''):1})
    g2=g*g
    v=w*w
    b,c,r,d=[L({(0,0,s):1}) for s in 'bcRd']
    t=w*r
    tbar=v*d
    T=lambda z:t-v*g*z
    U=lambda z:tbar-w*G*z
    J=lambda z:-w*G*(z-t)
    K=lambda z:-v*g*(z-tbar)
    assert J(T(b))==T(J(b))==K(U(b))==U(K(b))==b
    z=w*J(w*b)
    a=w*J(w*z)
    e=v*K(v*z)
    m=(g-1)*r
    assert a==G*G*(b+m)
    assert e==b-r+g*d
    assert (a-G*G*b)*(1+g)==(1-G*G)*r
    ds=[m+(-g-1)*c-w*g*r,m+(-w*g-1)*c-v*g*r,m+(-v*g2*g-1)*c-w*g2*r,
        m+(-v*g-1)*c-v*g2*d,(-v*G-1)*c-w*d]
    for x,l,h in zip([T(w*a),T(a),J(a),v*K(a),w*K(w*b)],
                     [-g,-w*g,-v*g2*g,-v*g,-v*G],ds):
        assert l*(c+x)==b+c+h
    assert g*(c+v*J(b-c))==c*(1+g)+t-b
    print('two-step maps, inverse rotations, five exterior tests and farthest vertex OK')


def bounds():
    check_pi()
    p=Q('3.14160')
    s,k=Q('.005'),Q('.01')
    C=lambda t:alternating(t,0,16)[0]
    S=lambda t:alternating(t,1,17)[1]
    a=Q('.314')
    assert Q('.866')**2<Q(3,4)<Q('.867')**2
    assert 5*s+Q('1.5')*k+2*p/23 < a
    assert C(p/23)>Q('.99') and C(a)>Q('.95')
    assert S(p/23)/C(p/23)<Q('.138') and 1/C(p/23)<Q('1.011')
    assert Q('1.5')*C(a)-Q('.867')*S(a)>Q('1.14')
    assert 1-a*a/6>Q('.98')
    assert Q('.5')/C(s/2)<Q('.502')
    assert k*s*Q('.251')<Q('.0001')
    assert Q('.7501')**2+(k/2+Q('.251')*s)**2<Q('.751')**2
    assert Q('.4999')*C(a)>k/2+Q('.251')*s
    assert Q('.751')**2*Q(8,3)<Q('1.51') and C(s)>Q('.999')
    assert Q('.4999')*Q('.98')*Q('1.5')>Q('.5')
    assert Q('.99')*Q('.999')*(Q('.4999')*Q('.98')*5-Q('.251'))>Q('1.51')
    assert Q('1.5')*C(a)>Q('.867')*S(a)
    assert 1+k*k<Q('1.00005')**2
    assert (Q('2.66')-s)**2>7
    assert Q('.75')+Q('2.66')*Q('1.00005')<Q('3.75')
    assert Q('1.00005')+Q('.25')+2<Q('3.75')
    assert (Q('.5')+Q('.867')*k+Q('.872')*Q('.138'))/(1+C(s)-s*Q('.138'))<Q('.32')
    assert Q('.866')-k/2-s*Q('.32')>Q('.859')
    assert Q('.867')+k/2+s*Q('.32')<Q('.88')
    assert Q('.859')**2/2>Q('.368')
    assert Q('.867')+(Q('.867')*Q('1.5')+1)/Q('.95')<Q('3.29')<Q('.368')*9
    assert (Q('.867')*5+Q('3.75'))/Q('.95')+Q('.16')*s<Q('8.52')<Q('.368')*24
    assert Q('.88')*Q('1.011')+2*Q('.867')/Q('.95')<Q('2.72')
    assert 1/Q('1.9')/8<Q('.066') and Q('2.72')+Q('.066')<Q('.368')*8
    print('all strict rational estimates OK')
    for n,v,u in [(23,1,13),(41,2,11),(101,3,13),(401,4,45)]:
        b=5*s+Q('1.5')*k+2*p/n
        z=(Q('.5')-Q(v,10))*C(b)-Q('.867')*b-Q('3.75')*s-k
        assert z*u>1
        print('p >=',n,'c/r <=',Q(v,20),'r/(1-H) >=',u,'product x 10000 >',int(10000*z*u))


if __name__=='__main__':
    check_formulas()
    bounds()
