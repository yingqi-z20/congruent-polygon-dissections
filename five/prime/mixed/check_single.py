"""Discrete checks of the single-small-angle proofs. Python integers only.

The sample of angles checks incidences, not the passage to a limit.
"""
from fractions import Fraction as Q
from itertools import product


def check(flag, *args):
    if not flag:
        raise ArithmeticError(args)


def vertices():
    # A row is a variable of a given type (0=P or 1=M), with label i*A+j*B.
    def columns(k, i, j):
        s = 1-2*k
        return {(k, i+s, j), (k, i, j-s), (1-k, i, j)}

    def row(k, i, j):
        s = 1-2*k
        return {(k, i-s, j), (k, i, j+s), (1-k, i, j)}

    for k, i, j in product(range(2), range(-3, 4), range(-3, 4)):
        for a,b,c in columns(k,i,j):
            check((k,i,j) in row(a,b,c))
    # Left endpoint 0; assume 0<A<B. All indices below are symbolic.
    def outside(v):
        return any(j <= 0 and i+j <= 0 and (abs(i)+abs(j)>0)
                   for k,i,j in columns(*v))

    occupied = set()
    def force(k,i,j,want):
        opt = {v for v in row(k,i,j) if not outside(v)
               and not (columns(*v) & occupied)}
        check(opt == {want}, opt, want)
        occupied.update(columns(*want))

    force(0,0,0,(0,0,1))
    force(1,0,0,(1,1,0))
    force(1,1,0,(1,2,0))
    force(0,2,1,(0,2,2))
    # The maximal endpoint follows by negation and exchanging P and M.
    check((1,2,0) in row(1,1,0))
    # At the upper contact, an unoccupied -A row and forbidden M_B,
    # P_3B, M_2B already contradict L_0=1.
    off = {(1,0,1),(0,0,3),(1,0,2)}
    for i,j in [(-1,0),(-1,1)]:
        if (i,j)==(-1,1):
            check(row(1,i,j) <= off)
        for k in range(2):
            off.update(row(k,i,j))
    check(row(0,0,0)-off == {(0,0,1)})
    check(row(0,0,1)-off == {(0,0,2)})
    check(row(0,0,2) <= off)
    print("line endpoints, two-step contact and three-column contradiction OK")


def angular(n=800):
    # pi=n, b=2*q, 0<s<=q<pi/2. Check which ties are possible.
    pairs = choice = 0
    for q in range(1,n//2):
        b = 2*q
        for s in range(1,q+1):
            pairs += 1
            def folded(x):
                return min(x%(2*n), (-x)%(2*n))
            if s<q:
                side = 1 if 2*b==n+s else -1
                check(all(folded(s+i*b*side) not in (s,n)
                          for i in (1,2)),b,s)
                for alpha in (0,n-s):
                    exceptions = []
                    for y in (q,n-q):
                        chi=folded(y+alpha)
                        if folded(chi-b)==n or (chi-b+s)%(2*n)==0 or \
                           folded(chi+b)==n or (chi+b-s)%(2*n)==0:
                            exceptions.append(y)
                    check(len(exceptions)<2, n,q,s,alpha)
                    if alpha==0:
                        check((q in exceptions)==(3*q==n))
                        check((n-q in exceptions)==(3*q==n+s))
                    else:
                        check((q in exceptions)==(3*q==n+2*s))
                        check((n-q in exceptions)==(q==2*s or 3*q+s==n))
                    choice+=1
            else:
                if any(folded(s+i*b) in (s,n) for i in (1,2)):
                    check(3*s==n or 5*s==n, s,q)
    print("pi units",n,"minimum directions",pairs,"exception tables",choice)


def algebra():
    # Rational polynomial identities in t=cos b and kappa. Denominators
    # have already been cleared. Each polynomial has t-degree <=4 and
    # kappa-degree <=1, so interpolation on the following grid suffices.
    for t,k in product(range(5), (1,2)):
        c2,u2=2*t*t-1,2*t
        c3,u3=4*t**3-3*t,4*t*t-1
        check((1+k*t)*(1+t)-k*(1-t*t)==(1+t)*(1-k*(1-2*t)))
        check(1+k*c2+u2*(1+k*t)==(1+2*t)*(1-k*(1-2*t)))
        check(1+k*c3+u3*(1+k*t)==4*t*(t-k*(1-2*t*t)))
        check(1+k*c2-u2*(1+k*t)==1-2*t-k)
    h=Q(2,9)
    check(5*h-4*h**3>1 and 5-12*Q(1,2)**2>0)
    check(1/(3-4*h*h)==Q(81,227))
    check(Q(81,227)**2< Q(25,2*81))
    print("four polynomial identities and rational inequalities OK")


if __name__ == "__main__":
    vertices()
    for n in (630,800,1155):
        angular(n)
    algebra()
