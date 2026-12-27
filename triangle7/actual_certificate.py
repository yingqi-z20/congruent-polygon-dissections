"""Finite parts of actual.md. Python 3.10+, python-flint, assertions enabled."""
from itertools import combinations
from math import comb
from flint import fmpz_poly, nmod_poly

# K = Z[omega,zeta], omega^2+omega+1 = 0, zeta^2 = 1+omega.
# zeta = exp(pi i/6). Each component is a polynomial in x over Z.
Z = fmpz_poly

def mul(a,b,c,d):
    q = b*d
    return a*c-q, a*d+b*c-q

class K:
    __slots__ = ('v',)

    def __init__(self,a=0,b=0,c=0,d=0):
        self.v = tuple(x if isinstance(x,Z) else Z([x]) for x in (a,b,c,d))

    def __bool__(self):
        return any(self.v)

    def __neg__(self):
        return K(*(-x for x in self.v))

    def __add__(self,o):
        if isinstance(o,int):
            a,b,c,d=self.v
            return K(a+o,b,c,d)
        return K(*(a+b for a,b in zip(self.v,o.v)))

    __radd__=__add__

    def __sub__(self,o):
        return self+(-o)

    def __rsub__(self,o):
        return (-self)+o

    def __mul__(self,o):
        if isinstance(o,int):
            return K(*(a*o for a in self.v))
        a,b,c,d=self.v
        e,f,g,h=o.v
        m,n=mul(a,b,e,f)
        if not (c or d or g or h):
            return K(m,n)
        j,k=mul(c,d,g,h)
        s,t=mul(a+c,b+d,e+g,f+h)
        return K(m+j-k,n+j,s-m-j,t-n-k)

    __rmul__=__mul__

    def __pow__(self,n):
        assert n>=0
        if n==0:return K(1)
        if n==1:return self
        b=self**(n//2)
        return b*b if n%2==0 else b*b*self

    def degree(self):
        return max(f.degree() for f in self.v)

    def mod(self,p=37,r=8):
        # zeta -> r, omega -> r^4
        assert (r**4-r**2+1)%p==0
        return sum((nmod_poly([int(t)%p for t in f.coeffs()],p)*pow(r,j,p)
                    for f,j in zip(self.v,(0,4,1,5))),nmod_poly([],p))

    def remove(self,q):
        # Divide out a linear factor a*x-b, a a positive integer.
        # Multiplying the quotient by any nonzero integer is immaterial.
        a,b=q
        assert a>0 and b.degree()<=0
        u=self
        while u.degree()>0:
            n=u.degree()
            t=K()
            for i in range(n,-1,-1):
                t=t*b+K(*(int(f[i])*a**(n-i) for f in u.v))
            if t:break
            v=K()
            t=K()
            for i in range(n,0,-1):
                t=t*b+K(*(int(f[i])*a**(n-i) for f in u.v))
                v=v+X**(i-1)*t*a**(i-1)
            assert not (v*(a*X-b)-u*a**n)
            u=v
        return u

W=K(0,1)
S=W**2
R=K(0,0,1)
X=K(Z([0,1]))
assert not (W**2+W+1) and not (R**2-W-1) and not (R**4-W)

def exclude(polys,roots,p=37,r=8):
    # The first polynomial below whose degree is unchanged provides a unit
    # leading coefficient modulo p. The common gcd modulo p must be constant.
    ok=False
    g=nmod_poly([],p)
    for f in polys:
        if not f:continue
        for root in roots:
            f=f.remove(root)
        m=f.mod(p,r)
        ok |= m.degree()==f.degree()
        g=g.gcd(m)
    assert ok and g.degree()==0, (ok,g,g.factor() if g else None)

def determinant(rows,probes):
    # For each specified column subset and degree j compute j! [z^j] det.
    # Each row contains a list of (column, order, derivative) entries.
    targets=set(m for m,j in probes)
    d=max(j for m,j in probes)
    state={(0,0):K(1)}
    for row in rows:
        future={}
        for (mask,i),v in state.items():
            if not v:continue
            for col,j,u in row:
                if i+j>d or mask>>col&1:continue
                m=mask|1<<col
                if not any(m&t==m for t in targets):continue
                a=comb(i+j,j)
                if (mask>>col).bit_count()%2:a=-a
                b=(m,i+j)
                future[b]=future.get(b,K())+a*v*u
        state=future
    return [state.get(pair,K()) for pair in probes]

def angular(U,T,probes):
    n=max(i for m,i in probes)
    E={(k,a):sum(u**k*t**a for u,t in zip(U,T))
       for k in range(12) for a in range(n+1) if (a+k)%3}
    rows=[[(k,a,e) for (k,a),e in E.items() if (k+a)%12==j and e]
          for j in range(12) if j%3]
    return determinant(rows,probes)

def data(name,a,b):
    p,q=R**a,R**b
    x=X
    if name=='same':
        P,Q=p**10,q**10
        h=2*S*(P+Q)*P*Q
        t=4*h*x
        B=h*(-x+2*x*x)
        C=h*(-x-2*x*x)
        diff=2*W*(P+Q)
        E=2*P*Q*(P*(3*x-2*x*x)+Q*(3*x+2*x*x))-2*P*W
        D=E+diff
        T=(K(),K(),t,B+p*D,B-p*D,C+q*E,C-q*E)
        angles=(0,4,8,a,a+6,b,b+6)
    elif name=='5A':
        T=(K(),K(),K(4),4*W-1,1-2*W,S-1+p*x,S-1-p*x)
        angles=(0,4,8,0,6,a,a+6)
    elif name=='5B':
        T=(K(),K(),K(1),(W-1)*x,1+S*x,x-1+p*W*x,x-1-p*W*x)
        angles=(0,4,8,0,6,a,a+6)
    else:
        assert name=='split'
        A=-2*(1+x)
        Y=-4*(x-1)*(x-W)*p**5
        J=-(S*A*A+3*p*Y+6*A*(1+W*x))
        h=6*S*A*Y
        T=[K(),K(),2*h,2*h*x]+[2*S*A*A*Y+W**j*J*A*A+S**j*2*S*Y*Y for j in range(3)]
        angles=(0,4,6,10,a,a+4,a+8)
    assert not sum(T)
    return [R**i for i in angles],T

def small():
    first=[(3542,11),(3541,12),(3446,13),(2006,13)]
    for a,b in combinations((1,3,5,7),2):
        b-=2
        probes=first+[(4052,15),(1910,15)]
        roots=[(1,K())]
        if b==5:
            roots.append((2,K(1)))
            if a==5:
                roots.extend((2,R**i) for i in (3,6,9))
        U,T=data('same',a,b)
        print('same',a,b,flush=True)
        exclude(angular(U,T,probes),roots)
    for a in (1,3,5):
        for name in ('5A','5B'):
            print(name,a,flush=True)
            probes=first+[(3030,12),(3029,13),(2934,14),(2550,16),
                          (3510,12),(3539,13),(1910,15),(1526,17)]
            roots=[(2,K(1))] if (a==5 and name=='5B') else []
            U,T=data(name,a,0)
            exclude(angular(U,T,probes),roots)
    for a in (1,3):
        print('split',a,flush=True)
        roots=[(1,f) for f in (K(1),K(-1),K(),W)]
        U,T=data('split',a,0)
        exclude(angular(U,T,first),roots)

# Signs in Q(sqrt(3)). A pair denotes h+k sqrt(3).
def dif(a,b):
    return a[0]-b[0],a[1]-b[1]

def prod(a,b):
    h,k=a
    r,s=b
    return h*r+3*k*s,h*s+k*r

def sign(a):
    h,k=a
    if h*k>=0:return int(h+k>0)-int(h+k<0)
    z=h*h-3*k*k
    assert z
    return 1 if z*h>0 else -1

def real_imag(z):
    # Twice the real and imaginary parts.
    assert z.degree()<=0
    a,b,c,d=(int(f[0]) for f in z.v)
    return (2*a-b,c-d),(c+d,b)

def impossible(ineq):
    # Test all intersections of non-parallel bounding lines.
    # Each inequality is a*x+b*y <= c.
    for (a,b,c),(r,s,t) in combinations(ineq,2):
        D=dif(prod(a,s),prod(b,r))
        if not sign(D):continue
        A=dif(prod(c,s),prod(b,t))
        B=dif(prod(a,t),prod(c,r))
        assert any(sign(dif(dif(prod(q,D),prod(h,A)),prod(k,B)))*sign(D)<0
                   for h,k,q in ineq)

def at_half(f,b):
    # A common factor 4 suffices since degree <= 2.
    assert f.degree()<=2
    return sum(K(*(int(h[i]) for h in f.v))*b**i*2**(2-i) for i in range(3))

def corners():
    cases=[('same',a,5,K(1)) for a in (1,3,5)]
    cases.extend(('same',5,5,R**i) for i in (3,6,9))
    cases.append(('5B',5,0,K(1)))
    for name,a,b,B in cases:
        U,T=data(name,a,b)
        T=[at_half(f,B) for f in T]
        assert T[2]
        # Vertex 1 is covered by copy 0, omega by copy 1.
        # Try each possible copy o covering omega^2.
        for o in range(7):
            ineq=[]
            for j,v in ((0,K(1)),(o,S)):
                for h,u in enumerate(U):
                    g=u*U[j]**11
                    for c in (K(1),W,S):
                        # 2 Re[c(g v + (t_h-g t_j) z)] >= -1.
                        re,im=real_imag(c*(T[h]-g*T[j]))
                        rhs=real_imag(c*g*v)[0]
                        ineq.append(((-re[0],-re[1]),im,(1+rhs[0],rhs[1])))
            impossible(ineq)
    print('apex systems',7*len(cases))

# Layer calculation in case 5A, with p^6 != 1.
orient=(K(1),W,S,K(1),K(-1))
cent=S-1
shifts=(K(),K(),K(4),4*W-1,1-2*W)
exception=(1+3*W,3*W-1,W-1,5*W-1)

def entry(k,a,d,is_pair):
    if is_pair:return 2*cent**a
    return sum(u**k*(t-u*d)**a for u,t in zip(orient,shifts))

def cofactor():
    # T and E for the three even columns k=0,2,4. The first three
    # columns in each determinant are the same odd columns 1,3,5.
    # Order of the appended column k in the series is 3-k (mod 6).
    T,E={},{}
    for is_pair,store in ((False,T),(True,E)):
        for k in (0,2,4):
            rows=[]
            for j in (1,2,4,5):
                row=[]
                for l,h in enumerate((1,3,5,k)):
                    for a in range((j-h)%6,17,6):
                        v=entry(h,a,X,is_pair and l==3)
                        if v:row.append((l,a,v))
                rows.append(row)
            values=determinant(rows,[(15,a) for a in range(17)])
            store[k]={a:v for a,v in enumerate(values) if v}
            assert min(store[k])=={0:9,2:7,4:11}[k]
    f=T[2][7]*E[0][9]
    g=T[0][9]*E[2][7]
    checks=[]
    for i,j,n,amin,amax in ((0,2,22,7,15),(0,4,20,9,11)):
        v=K()
        for k,l,sgn in ((i,j,1),(j,i,-1)):
            for a,t in T[k].items():
                b=n-a
                if b not in E[l]:continue
                assert amin<=a<=amax and a%2==1
                v+=sgn*comb(n,a)*t*E[l][b]*f**((a-amin)//2)*g**((amax-a)//2)
        checks.append(v)
    exclude(checks,[(1,d) for d in exception])
    print('layer parameters',len(exception))

def layer(i):
    # Here x represents the unknown p, rather than a translation.
    d=exception[i]
    if i==0:
        m=3
        probes=[(28605,24),(28605,30)]
    else:
        m=2
        probes=[(255,17),(255,23)]
    n=max(a for _,a in probes)
    cols=[(b,k) for b in range(m)for k in range(6)if b or k%2]
    rows=[]
    for b in range(m):
        for j in (1,2,4,5):
            row=[]
            for index,(l,k) in enumerate(cols):
                if l!=b and not(l==b+1 and k%2==0):continue
                for a in range((j-k)%6,n+1,6):
                    h=entry(k,a,d,l!=b)
                    if h:row.append((index,a,h*X**(a*b)))
            rows.append(row)
    vals=determinant(rows,probes)
    exclude(vals,[(1,K())]+[(1,R**h)for h in range(0,12,2)],97,6)
    print('layer minors',i)

def blocked():
    # d = 3 omega - 1. Four rows indexed by (sign,1 or 2), each
    # recording the difference between sign*omega^j and sign*1.
    from collections import Counter
    d=exception[1]
    def term(v):
        assert v.degree()<=0
        a,b,c,e=(int(f[0]) for f in v.v)
        assert c==e==0
        return a,b
    def check(k,pair):
        matrix=[]
        for sign0 in (1,-1):
            for j in (1,2):
                row=[Counter() for _ in range(4)]
                for m,coeff in ((j,1),(0,-1)):
                    h=sign0*W**m
                    for u,t in zip(orient,shifts):
                        ind=next(i for i in range(6)
                                 if not (h*u-(-1)**(i//3)*W**(i%3)))
                        loc=term(h*(t-u*d))
                        row[ind%3][loc]+=coeff*(-1)**(ind//3)
                        if not pair and k==ind%3:row[3][loc]+=coeff
                    if pair and m==k:row[3][term(h*cent)]+=coeff
                matrix.append(row)
        state={0:Counter({(0,0):1})}
        for row in matrix:
            nxt={}
            for mask,P in state.items():
                for j,Q in enumerate(row):
                    if mask>>j&1:continue
                    Z0=nxt.setdefault(mask|1<<j,Counter())
                    sign1=(-1)**((mask>>j).bit_count())
                    for (a,b),h in P.items():
                        for (l,m),s in Q.items():
                            Z0[a+l,b+m]+=sign1*h*s
            state=nxt
        return sum(v!=0 for v in state[15].values())
    ext=[check(i,True) for i in range(3)]
    main=[check(i,False) for i in range(3)]
    print('blocked',ext,main)
    assert not any(ext) and any(main)

if __name__=='__main__':
    assert __debug__
    small()
    corners()
    cofactor()
    for i in (0,2,3):layer(i)
    blocked()
    print('All checks passed.')
