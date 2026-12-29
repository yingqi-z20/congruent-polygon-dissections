"""Independent algebra checks for the small-angle proof. No continuous case is decided by sampling."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from math import gcd
from itertools import product


def check(v, *extra):
    if not v:
        raise ValueError(*extra)


def multiply(p, q):
    t = Counter()
    for i, a in p.items():
        for j, b in q.items():
            t[i+j] += a*b
    return t


def filters(a,b,d):
    # Laurent shifts for Y,P,M in terms of the signed function Q.
    D = a+b
    Y = Counter([0,D,2*D])
    P = Counter([b,D+b])
    P[D] -= 1
    M = Counter([a,D+a])
    M[D] -= 1
    K = Y.copy()
    K.update({k-d:v for k,v in P.items()})
    K.update({k+d:v for k,v in M.items()})
    return [dict((i,v) for i,v in f.items() if v) for f in (Y,P,M,K)]


def classify(a,b,d):
    if a*b:
        return a==b and (2*abs(d)==a or abs(d)==2*a)
    g = abs(d+a-b)
    return 2*g==a+b or g==2*(a+b)


def halfline(a,b,d):
    # Integer delays suffice for this cross-check. Time is in steps of the
    # reciprocal common denominator. The proof for all reals is in 半轴递推.md.
    D = a+b
    Y,P,M,K = filters(a,b,d)
    v = min(K)  # after cancellation, essential if a or b vanishes
    lead = K[v]
    check(lead in (1,2),a,b,d)
    steps = [(i-v,w) for i,w in K.items() if i>v]
    stream = []
    past = lambda k: stream[k] if k>=0 else 0
    for i in range(10*max(D,abs(d))):
        t = 1 - sum(w*past(i-k) for k,w in steps)
        stream.append(t if lead==1 else Q(t,lead))
        y = past(i)+past(i-D)+past(i-2*D)
        p = past(i-b)-past(i-D)+past(i-D-b)
        m = past(i-a)-past(i-D)+past(i-D-a)
        if min(y,p,m)<0 or max(y,p,m)>1:
            return False
    return True


def test_grid(N):
    hits = []
    checks = 0
    for D in range(1,N+1):
        for a in range(D//2+1):
            b = D-a
            for d in range(-3*D,3*D+1):
                if gcd(a,b,d)!=1:
                    continue
                checks += 1
                result = halfline(a,b,d)
                check(result==classify(a,b,d),a,b,d,result)
                if result:
                    hits.append((a,b,d))
    print('half-line rational tests',checks,'D <=',N,'|d| <= 3D')
    print('primitive a <= b retained',sorted(hits))


def algebra():
    for a,b,d in product(range(9),range(9),range(-24,25)):
        if not a+b:
            continue
        Y,P,M,K = filters(a,b,d)
        lhs = multiply(P,Counter([a,-b]))
        lhs.update(M)
        rhs = multiply(M,Counter([-a,b]))
        rhs.update(P)
        check(lhs==rhs==Counter(Y),a,b,d)
        D = a+b
        if a==0:
            check(K==Counter([0,b,2*b,2*b-d,d]))
        if b==0:
            check(K==Counter([0,a,2*a,-d,2*a+d]))
        if b==2 and d==1:
            check(K==Counter([0,1,D,2*D-1,2*D]))
        if a and b and d==D:
            check(multiply(K,{a:1})==Counter([0,D,D+a,D+2*a,2*D+2*a]))
    print('two eliminations and four short recurrences OK')
    y = []
    for _ in range(4):
        x = (1-2*(y[-1] if y else Q(0)))/3
        y.append(1-2*x-sum(y[-2:]))
    check(y==[Q(1,3),Q(4,9),Q(4,27),Q(-5,81)])
    print('quarter-turn tie',*(str(t) for t in y))


def paths():
    # Words are written in execution order. We collect the terms I_... .
    for case in (1,2):
        for depth in (2,3):
            layers = Counter()
            def add(w,c):
                cost = sum(w)
                if cost>depth:
                    return
                layers[w if cost==depth else ()] += c
                add(w+(1,),-c)
                add(w+(2,),-c)
            if case==2:
                add((),1)  # F = I - F_T - F_V - Z
            else:
                # Y = I - Y_T + Y_{V T} - M_G ; test Y - Y_V.
                def plus(w,c):
                    cost=sum(w)
                    if cost>depth:
                        return
                    layers[w if cost==depth else ()]+=c
                    plus(w+(1,),-c)
                    plus(w+(1,2),c)
                plus((),1)
                plus((2,),-1)
            targets={2:Counter({(1,1):1,(2,):-1}),
                     3:Counter({(1,1,1):-1,(2,1):1,(1,2):1})}
            check(layers==targets[depth],case,depth,layers)
    print('two- and three-step indicator identities OK')
    # Signed physical rotations, basis (A,B,U). No chart half-turn is included.
    for eps,case in product((1,-1),('internal','positive','negative')):
        def step(s):
            if case=='internal':
                return eps*s,(0,-eps*s,-eps*s)
            if case=='positive':
                return eps*s,(0,s,s)
            return eps*s,(s,0,-s)
        s,v=step(1)
        t,w=step(s)
        check(t==1)
        if case=='internal':
            z=(-1,0,0)
        else:
            z=tuple(x+y for x,y in zip(v,(-1,0,0) if case=='positive' else (0,-1,0)))
        rot=tuple(x+y-z0 for x,y,z0 in zip(v,w,z))
        check(rot==(1,0,0) if eps==-1 and case=='internal' else
              abs(rot[2])==(2 if case=='internal' else 1))
        print('rotation',case,eps,rot)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--limit',type=int,default=64)
    args=parser.parse_args()
    algebra()
    paths()
    test_grid(args.limit)
