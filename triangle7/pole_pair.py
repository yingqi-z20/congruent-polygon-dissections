"""Final finite checks in the one-pair case of pole.md."""
from collections import Counter
from itertools import combinations, permutations, product
from math import lcm
from pole_certificate import (Cancel, POWERS, plus, sub, mul, times, units,
                              remainder, append)

assert __debug__

def height(j,i):
    # Seven times the height of R^i t, for t=T,P,Q respectively.
    w = [0]*7
    a,b = POWERS[2*i%6]
    w[2*j],w[2*j+1] = 7*b,7*(a+b)
    return tuple(w)

def matrix():
    z = (0,)*7
    m = (0,)*6+(7,)
    W = [[[] for j in range(7)] for i in range(3)]
    for i in range(3):
        t,p,q,w = height(0,i),height(1,i),height(2,i),height(0,i-1)
        H = plus(w,plus(p,q))
        c = tuple(u//7 for u in plus(H,plus(t,plus(p,q))))
        for j in range(3):
            if i==j:
                A = [(z,1),(p,1),(plus(p,w),-1)]
            else:
                A = [(z if (j-i)%3==1 else t,1)]
            W[i][j] = A
            W[i][j+3] = [(sub(H,v),a) for v,a in A]
        W[i][6] = [(c,1),(sub(sub(H,c),m),1)]
    return W

def minor(W,cols):
    C = Counter()
    for a,b,c in permutations(cols):
        s = 1 if (b-a)*(c-a)*(c-b)>0 else -1
        for (u,x),(v,y),(w,z) in product(W[0][a],W[1][b],W[2][c]):
            C[plus(plus(u,v),w)]+=s*x*y*z
    return [(v,k) for v,k in C.items() if k]

def maximal(rows):
    out = []
    for M in sorted(rows,key=len):
        if not any(all(not any(remainder(v,M)) for j,v in N) for N in out):
            out.append(M)
    return out

def horizontal(v):
    assert v[-1]==0
    return tuple(z for a,b in zip(v[:6:2],v[1:6:2]) for z in (b-a,-a))+(0,)

class Double(Cancel):
    # After horizontal differentiation each coefficient is itself linear.
    def search(self,M):
        if M in self.seen:
            return
        self.seen.add(M)
        if self.excluded(M):
            return
        for g in self.G:
            H = {}
            for v,c in g:
                a = remainder(v,M)
                H[a] = plus(H.get(a,(0,)*7),c)
            q = [(a,b) for a,b in H.items() if any(remainder(b,M))]
            if not q:
                continue
            x,y = q[0]
            # Either its coefficient vanishes, or another exponent agrees.
            self.search(append(M,y))
            for z,w in q[1:]:
                self.search(append(M,sub(x,z)))
            return
        self.lines.append(M)

def final_check(M):
    # Only parameters x5 and m remain free, and T,P,Q do not depend on m.
    assert [j for j,v in M]==list(range(5))
    assert all(v[-1]==0 for j,v in M)
    d = lcm(*(v[j] for j,v in M))
    x = [-v[5]*(d//v[j]) for j,v in M]+[d]
    T,P,Q = [tuple(x[j:j+2]) for j in (0,2,4)]
    J = mul((0,-1),T)
    H = plus(J,plus(P,Q))
    c7 = plus(H,plus(T,plus(P,Q)))
    v = times(sub(mul(T,sub(T,H)),mul(J,sub(P,Q))),49)
    v = plus(v,times(mul(c7,sub(times(H,7),c7)),3))
    assert v!=(0,0)

def verify():
    W = matrix()
    cols = [(0,1,2)]
    cols.extend((i,j,6) for i,j in combinations(range(6),2) if i%3!=j%3)
    G = sorted([minor(W,c) for c in cols],key=len)
    U = units(7)
    bad = [U[:2],U[2:4],[(0,1,1,0,0,0,0),(-1,-1,0,1,0,0,0)],U[6:]]
    first = Cancel(G,bad)
    first.search(())
    spaces = maximal(first.lines)
    print('One pair, first branching',len(first.seen),len(first.lines),len(spaces))
    assert len(spaces)==6
    D = []
    for c in product(*[(i,i+3) for i in range(3)]):
        if len({q//3 for q in c})==1:
            continue
        D.append([(v,times(horizontal(v),e)) for v,e in minor(W,c)])
    second = Double(D,bad)
    for M in spaces:
        # Since m is free, the two summands of the final column vanish
        # separately in every minor involving that column.
        assert all(v[-1]==0 for j,v in M)
        for c in combinations(range(7),3):
            values = Counter()
            for v,k in minor(W,c):
                values[remainder(v,M)]+=k
            assert not any(values.values())
        second.search(M)
    spaces = maximal(second.lines)
    print('One pair, derivative branching',len(second.seen),len(second.lines),len(spaces))
    assert len(spaces)==6
    for M in spaces:
        final_check(M)

if __name__=='__main__':
    verify()
