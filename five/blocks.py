"""Second-order Schur blocks of eight rotation-partner patterns.  z=r^(6l)."""
import sympy as sp
from functools import cache
from itertools import product,combinations_with_replacement
from math import factorial
r,z,e=sp.symbols("r z e")
vs=sp.symbols("a b c d f g")
eta=(1,e,e-1,-1,-e,1-e)
orientations=[
    (4,[0,3],[1,2],[0,-1]),
    (3,[0,3],[0,-1],[0,1]),
    (3,[0,2],[0,-1],[-1,0]),
    (2,[0,-1],[0,1],[1,0]),
    (4,[0,1],[0,2],[0,0]),
    (4,[0,1],[0,2],[0,3]),
    (4,[0,1],[0,-1],[0,0]),
    (4,[0,1],[0,-1],[0,3]),
]
def norm(q):
    q=sp.expand(q)
    terms=sp.collect(q,e,evaluate=False)
    return sp.expand(sum(t*eta[int(k.as_powers_dict().get(e,0))%6] for k,t in terms.items()))
def order(f,var=z):
    exps=[t.as_powers_dict().get(var,0) for t in sp.Add.make_args(f)]
    return min(exps),max(exps)

class Block:
    def __init__(self,case):
        n,*angles=orientations[case]
        self.n=n
        self.shifts=[(0,0),(0,0)]+[(vs[i],vs[i+1])for i in range(0,6,2)]
        self.angles=[[0,0],[1,0]]+angles
        self.case=case
        self.offset=3 if case>=4 else 0
    @cache
    def term(self,j,p=0,q=0):
        U=sp.zeros(2)
        for i,(a,b) in enumerate(self.angles):
            rev=i>=self.n
            for side in (0,1):
                u,v=self.shifts[i][::(-1)**side]
                t=(-1)**side
                U[side,side^rev]+= (z*r**j)**(t*a)*eta[t*b*j%6]*u**p*v**q/(factorial(p)*factorial(q))
        return U.applyfunc(norm)
    def left(self,j):
        A,B,C,D=self.term(j)
        if self.case==2:
            return sp.Matrix([[-1,1]])
        if self.case==3:
            return sp.Matrix([[-1/(z*r**j),1]])
        return sp.Matrix([[-C,A]])
    def right(self,j):
        A,B,C,D=self.term(j)
        if self.case==2:
            return sp.Matrix([[-eta[-j%6]/(z*r**j)],[1]])
        if self.case==3:
            return sp.Matrix([[-1],[1]])
        return sp.Matrix([[-B],[A]])
    @cache
    def det(self,j):
        return norm(self.term(j).det())
    def matvec(self,A,B):
        return (A*B).applyfunc(norm)

    def block(self,j,k):
        p,q=(2+k-j)//2,(2+j-k)//2
        nxts=[]
        if p:nxts.append((1,0))
        if q:nxts.append((0,1))
        den=1
        val=self.matvec(self.term(j,p,q),self.right(j))
        for i,l in nxts:
            h=j+i-l
            a=self.matvec(self.term(j,i,l),self.right(j))
            a=self.matvec(self.term(h).adjugate(),a)
            a=self.matvec(self.term(h,p-i,q-l),a)
            val=(self.det(h)*val-den*a).applyfunc(norm)
            den=norm(den*self.det(h))
        return norm((self.left(k)*val)[0])
    def area(self):
        v=self.term(0).adjugate()*sp.ones(2,1)
        return norm((self.left(1)*self.term(0,1,0)*v)[0].subs(z,1))
    def length(self):
        # 3n mode to 3n+2, r^(3n)=1, z=1/r^3, e^(3n)=-1
        v=self.term(3).adjugate()*sp.ones(2,1)
        u=self.term(4).adjugate()*self.term(3,1,0)*v
        f=self.left(5)*(self.det(4)*self.term(3,2,0)*v-self.term(4,1,0)*u)
        return norm(f[0].subs(z,1/r**3))
    def evenmom(self,j,d):
        h0=self.term(j).adjugate()*sp.ones(2,1)
        if d==1:
            val=self.left(j+1)*self.term(j,1,0)*h0
        else:
            u=self.term(j+1).adjugate()*self.term(j,1,0)*h0
            val=self.left(j+2)*(self.det(j+1)*self.term(j,2,0)*h0-self.term(j+1,1,0)*u)
        return norm(val[0].subs(z,1/r**j))
    def items(self):
        k0=self.offset
        for j in (-1,1):
            assert self.det(j+k0)==0
            assert self.matvec(self.term(j+k0),self.right(j+k0))==sp.zeros(2,1)
            assert self.matvec(self.left(j+k0),self.term(j+k0))==sp.zeros(1,2)
        if not k0:
            yield 'area', self.area()
            yield 'length',self.length()
        else:
            yield 'area',self.evenmom(0,2)
            yield 'one',self.evenmom(1,1)
            yield 'three',self.evenmom(3,1)
        for j,k in [(-1,1),(-1,-1),(1,-1),(1,1)]:
            yield (j,k),self.block(j+k0,k+k0)
