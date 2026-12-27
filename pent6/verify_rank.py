"""Exact small checks for 五边形平移秩.md and 五边形反对称分支.md.
Uses Python 3.9+ and SymPy. Run without -O so that assertions execute.
"""
from itertools import product
from math import prod
import sympy as s
from sympy import Matrix as M

if not __debug__:
    raise RuntimeError('Assertions must be enabled')

r=s.Symbol('r')
phi=sum(r**j for j in range(5))
L=[0,0,-2,1,-1]
Ls=sum(z*r**j for j,z in enumerate(L))


def red(x,t=r,p=phi):
    a,b=s.fraction(s.cancel(x))
    return s.rem(a*s.invert(b,p,t),p,t)


def tangent():
    d=s.Symbol('d')
    norm=lambda z:red(z,d,d**2+3)
    O=s.eye(5)[:,[1,2,3,4,0]]
    T=s.eye(5)+(d-1)*O/2+(-d-1)*O.T/2
    U=T.T
    H=M([0,-1,0,0,1])
    G=M([0,1-d,3+d,d-3,-1-d])/2
    assert (U*G-T*H).applyfunc(norm)==s.zeros(5,1)
    z=M([[2,-8,7+5*d,7-5*d,-8]])/10
    assert (z*(U+s.ones(5)/5)-T[0,:]).applyfunc(norm)==s.zeros(1,5)
    def J(a):
        b=a.applyfunc(lambda t:t**2)
        b[0]-=sum(b)
        return b
    assert (T*J(G)-U*J(H)).applyfunc(norm)==M([0,-4*d,2*d,-2*d,4*d])
    print('Second-order obstruction verified')


def modrank(A,q):
    # Gaussian elimination over F_q
    A=M(A)%q
    n=0
    for j in range(A.cols):
        i=next((i for i in range(n,A.rows) if A[i,j]),None)
        if i is None:continue
        A.row_swap(i,n)
        A[n,:]=A[n,:]*pow(int(A[n,j]),-1,q)%q
        c=A[:,j]; c[n]=0
        A=(A-c*A[n,:])%q
        n+=1
    return n


def model(x,q,L):
    # Character identities on the rank-three curve
    a,b=x[-2:]
    assert ((a+b)*(a*b-1)+1)%q==0
    assert ((a*b-1)+b*(a+b))%q or ((a*b-1)+a*(a+b))%q
    assert all((4*u-1)%q for u in x)
    assert (x[0]*a*b+b-1)%q==0
    assert (x[1]*a*b-a*b+1)%q==0
    assert (x[2]*a-1+a*a+a*b)%q==0
    assert prod(x)%q==1
    assert all((x[i]*x[(i+1)%5]*(1-x[(i+3)%5])-1)%q==0 for i in range(5))
    D=[1]
    for i in range(5):
        D.append(D[-1]*prod(pow(x[(i+j)%5],k,q) for j,k in enumerate(L))%q)
    assert D.pop()==1
    return D


def rank_three():
    q=19
    cand=list(product(range(q-1), repeat=2))
    for x,exp in [([13,16,15,2,12],[(0,16),(12,9)]),
                  ([4,11,11,4,9],[(0,16)])]:
        good=[]
        for p,w in cand:
            d=model(x,q,[0,p,w,-1-w,-1-p])
            if all((d[(i+1)%5]-d[(i+2)%5]*pow(x[(i+1)%5],-1,q)
                    +x[i]*(d[(i+3)%5]-d[(i+4)%5]))%q==0 for i in [0,3]):
                good.append((p,w))
        assert good==exp
        cand=good
        print('Residues (p,q) modulo 18',cand)
    # Cusp valuations, leading signs and coefficients after scaling leading term
    p,w=s.symbols('p w')
    coeff=[0,p,w,-1-w,-1-p]
    v=[0,1,-1,-1,1]
    u=[0,1,0,0,-1]
    vec=[0]*5
    val=[];sgn=[];der=[]
    for i in range(5):
        val.append(s.expand(sum(v[j]*vec[j] for j in range(5))))
        sgn.append(s.expand(vec[1]+vec[2]).subs({p:0,w:0})%2)
        der.append(s.expand(sum(u[j]*vec[j] for j in range(5))))
        vec=[vec[j]+coeff[(j-i)%5]for j in range(5)]
    B=-p-2*w-2;C=-3*p-w-2
    assert val==[0,0,B+1,C,B]
    assert sgn[1]==0 and sgn[3]==1
    assert der[1]==2*p+1 and der[3]==p+1
    print('Cusp orders verified')


def unit(C,E):
    c=(2*s.Integer(C)+E)/5
    d=(2*s.Integer(E)-C)/5
    T=c*(r-r**4)+d*(r**2-r**3)
    return red((1+T)/(1-T))


def cubic():
    a,b,C,E,J=s.symbols('a b C E J')
    p=[s.Rational(1,2),a,b,1-b,1-a]
    x=[p[(i+1)%5]*(1-p[i]) for i in range(5)]
    h=1;total=0
    for i in range(5):
        total+=h
        h=s.factor(-h*prod(x[(i+j)%5]**k for j,k in enumerate(L))/p[(i+1)%5])
    g=a*(1-a)*b*(1-b)+2
    P=(a**5-4*a**4+9*a**3-10*a**2+8*a-4)*b-a**5+4*a**4-3*a**3-8*a**2+8*a+4
    rem=s.rem(s.numer(s.factor(total)),g,b)
    assert s.cancel(rem+8*P/(a-1)**3)==0
    cases=[(a**3-4*a**2+6*a-2,a**2-4*a+5,(-1,-3,-5),3),
           (a**3-3*a**2-a-1,-a**2/2+2*a-s.Rational(1,2),(-3,1,5),4),
           (a**3-4*a+4,a**2/2+a,(3,-1,5),1)]
    assert s.expand(s.resultant(P,g,b)+4*(a-1)*prod(z[0]for z in cases))==0
    for f,z,sol,k in cases:
        assert s.Poly(f,a).is_irreducible
        assert red(-P.subs(b,0)/P.coeff(b),a,f)==z
        rem=s.rem((2*z-1)*(2*a-1)-E*(2*a-1)-C*(2*z-1)+J,f,a)
        assert s.linsolve(s.Poly(rem,a).all_coeffs(),(C,E,J))==s.FiniteSet(sol)
        assert red(unit(*sol[:2])-r**k)==0
    for c,e,k in [(-1,-1,1),(-1,1,3),(1,-1,2),(1,1,4)]:
        assert red(unit(c,e)+r**k)==0
    print('Cubic resultant and unitary ratios verified')


def mixed():
    q=19
    x=[13,16,15,2,12]
    D=M(model(x,q,L))
    A=s.eye(5)
    for i in range(5):
        A[i,(i+1)%5]=1;A[(i+1)%5,i]=x[i]
    def left(i):
        a=s.zeros(1,5)
        for k,w in enumerate([0,1,-pow(x[(i+1)%5],-1,q),x[i],-x[i]]):
            a[(i+k)%5]=w
        return a%q
    Y=M.vstack(left(0),left(1))
    assert Y*A%q==s.zeros(2,5) and Y*D%q==s.zeros(2,1)
    def solve(c):
        z=s.zeros(5,1);z[:3,:]=A[:3,:3].inv_mod(q)*c[:3,:]
        return z%q
    b=solve(D);assert (A*b-D)%q==s.zeros(5,1)
    N=s.eye(5)[:,3:]-M.hstack(*(solve(A[:,j])for j in [3,4]))
    assert A*N%q==s.zeros(5,2)
    leftblocks=[];rightblocks=[]
    for j in range(3):
        dh=s.zeros(5,1)
        for i in range(4):
            dh[i+1]=dh[i]+L[(j-i)%5]-L[(4-i)%5]
        da=s.zeros(5);da[j+1,j]=x[j];da[0,4]=-x[4]
        leftblocks.append(Y*da*N)
        rightblocks.append(Y*(s.diag(*D)*dh-da*b))
    left=s.kronecker_product(M.vstack(*leftblocks),s.eye(4))
    target=s.kronecker_product(M.vstack(*rightblocks),s.eye(4))
    e=M.hstack(s.eye(4),-s.ones(4,1))
    for sign,k in [(1,0)]+[(-1,j) for j in range(5)]:
        C=M.vstack(*(M.hstack(*(Y[row,(i-1)%5]*e[:,i]-
             sign*Y[row,(i+1)%5]*x[i]*e[:,(i+k)%5] for i in range(5)))for row in range(2)))
        lhs=M.hstack(left,s.kronecker_product(s.eye(3),C))
        ranks=(modrank(C,q),modrank(lhs,q),modrank(M.hstack(lhs,target),q))
        print('mu = %d * r^%d, ranks'% (sign,k),ranks)
        assert ranks==(5,23,24)


def weights(p,q,E=(),lam=()):
    assert all(v%q and (v-1)%q for v in p)
    assert prod(p)%q==prod(1-v for v in p)%q==q-1
    x=[p[(i+1)%5]*(1-p[i])%q for i in range(5)]
    h=[1]
    for i in range(5):
        t=-h[-1]*pow(p[(i+1)%5],-1,q)
        t*=prod(pow(x[(i+j)%5],v,q) for j,v in enumerate(L))
        t*=prod(pow(lam[(i+j)%5],v,q) for j,v in enumerate(E))
        h.append(t%q)
    assert h.pop()==1
    return h


def positive():
    data={1:[[1,17,3,13,4],[1,17,3,5,12],[1,17,10,3,7]],
          3:[[1,3,4,17,13],[1,3,12,17,5],[1,14,14,17,11]],
          4:[[1,12,13,14,17],[1,12,5,3,17],[1,4,1,15,17]]}
    for k,points in data.items():
        q=19
        rows=[]
        for l in points:
            sums=[l[i]+l[(i+k)%5]for i in range(5)]
            assert sum(l)%q==0 and (prod(l)+prod(sums))%q==0
            grad=[(pow(l[i],-1,q)-pow(sums[i],-1,q)-pow(sums[(i-k)%5],-1,q))%q
                  for i in range(5)]
            assert len(set(grad))>1
            p=[l[(i+k)%5]*pow(sums[i],-1,q)%q for i in range(5)]
            h=weights(p,q)
            assert sum(h)%q==0
            rows.append([sum(h[i]*sum(l[(t+j)%5]for t in range(i))for i in range(5))%q
                         for j in range(4)])
        e=M.hstack(s.eye(4),-s.ones(4,1))
        anti=s.eye(4)+M.hstack(*(e[:,(k+1-j)%5]for j in range(4)))
        assert modrank(M.vstack(M(rows),anti),q)==4
        twostar=red((r-r**k)*Ls-r)
        assert twostar=={1:-r,3:-3*r-3*r**3,4:-2-2*r**2-2*r**3}[k]
        ell=red(r/(r-1)-Ls)
        t=red((1-r**k)/(1/r+r-2));u=red((1/r-1)*t-1)
        z=twostar/(2*(1-r))
        assert red(r**k*z.subs(r,1/r)-z-t-ell*u)==0
        print('k =',k,'rank 4, 2E =',twostar)
    q=7;k=4;a=[2,2,3,2,5]
    b=[a[(i+k)%5]for i in range(5)]
    ab=[u*v for u,v in zip(a,b)]
    assert prod(a)%q==1
    assert (prod(1-v for v in a)+prod(1-v for v in ab))%q==0
    gr=lambda v:v*pow(v-1,-1,q)
    assert len(set((gr(a[i])-gr(ab[i])-gr(ab[(i-k)%5]))%q for i in range(5)))>1
    p=[(1-b[i])*pow(1-ab[i],-1,q)%q for i in range(5)]
    assert p==[2,5,3,6,4]
    h=weights(p,q,[-1,0,-1,-1],a)
    assert h==[1,3,4,2,6] and sum(h)%q==2
    print('Final obstruction mod 7',p,h,sum(h)%q)


if __name__=='__main__':
    tangent()
    rank_three()
    cubic()
    mixed()
    positive()
    print('All checks passed')
