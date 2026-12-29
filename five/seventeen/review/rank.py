# Specialized from five/thirteen/review/rank.py for the order 102 exceptions.
"""Check the translation tables at n=17 independently of Laurent interpolation.

No imports from the original calculations. Compute every block at its own
frequency, using the five isometries. Check the proposed direction and
tangent in Z[zeta_102]. For a rank lower bound work modulo a prime with a
primitive 102nd root. Only the Python standard library is used.
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import isqrt


def test(ok, info):
    if not ok:
        raise AssertionError(info)


# Power basis of Z[zeta_102]. Phi_102(X) Phi_6(X) = X^34-X^17+1.
def cyclotomic():
    c = [1]+[0]*16+[-1]+[0]*16+[1]
    p = [0]*33
    for i in reversed(range(33)):
        a = p[i] = c[i+2]
        c[i] -= a
        c[i+1] += a
        c[i+2] -= a
    test(not any(c) and p[32]==1, 'division')
    return [(i,a) for i,a in enumerate(p[:32]) if a]


phi = cyclotomic()


class Ring:
    def __init__(self,v):
        v = list(v)
        while len(v)>32:
            x = v.pop()
            if x:
                for i,c in phi:
                    v[len(v)-32+i] -= c*x
        self.v = tuple(v+[0]*(32-len(v)))

    def __bool__(self):
        return any(self.v)

    def __neg__(self):
        return Ring([-a for a in self.v])

    def __add__(self,b):
        if type(b)==int:
            return Ring([self.v[0]+b,*self.v[1:]])
        return Ring([a+c for a,c in zip(self.v,b.v)])

    __radd__ = __add__

    def __sub__(self,b):
        return self+(-b)

    def __rsub__(self,b):
        return b+(-self)

    def __mul__(self,b):
        if type(b)==int:
            return Ring([a*b for a in self.v])
        v = [0]*63
        for i,x in enumerate(self.v):
            if x:
                for j,y in enumerate(b.v):
                    v[i+j] += x*y
        return Ring(v)

    __rmul__ = __mul__


Z = [Ring([1])]
for j in range(102):
    Z.append(Z[-1]*Ring([0,1]))
test(not (Z.pop()-1) and all(Z[j]-1 for j in (6,34,51)), 'root')
# A different prime from all three in the original rank calculations.
P = 61507
u = 7686


def reduce_roots(P,u):
    test(all(P%d for d in range(2,isqrt(P)+1)), 'prime')
    test(pow(u,102,P)==1 and all(pow(u,j,P)!=1 for j in (51,34,6)),'order')
    test((sum(v*pow(u,j,P) for j,v in phi)+pow(u,32,P))%P==0,'reduction')
    return [pow(u,j,P) for j in range(102)]


modZ = reduce_roots(P,u)


def conjugate(a):
    return a if type(a)==int else sum(c*Z[-i] for i,c in enumerate(a.v) if c)


def config(mirror,i):
    # Actual angle exponents, first two translations zero. A pair
    # (a,e) denotes z -> zeta^a * S^e(z) + t.
    e,eb,r,rb = Z[17],Z[-17],Z[6],Z[-6]
    d,db = 1-Z[34],1-Z[-34]
    if mirror:
        initial = [(0,0),(0,1)]
        rest = [(51,23,-11),(17,-17,57),(17,-17,6),(17,34,57),
                (17,34,6),(51,23,-34),(34,6,-11),(23,-11,6)][i]
        cfg = initial+[(x,int(k==2 and i>=5)) for k,x in enumerate(rest)]
        point = [(2,eb,e),(eb,e,2),(eb,e,0),(eb,d,2),(eb,d,0),
                 (2,eb,db),(d,0,e),(eb,e,0)][i]
        tan = {2:(0,rb,1,0,0,0),4:(0,e,r*eb,1,0,0),
               6:(0,0,0,0,r,1),7:(0,rb,1,0,0,0)}
        base = 3 if i in (1,2,3,4) else 0
    else:
        initial = [(0,0),(6,0)]
        rest = [(51,40,-17),(51,-17,17),(34,-17,-6),(-17,17,6),
                (17,34,0),(17,34,51),(17,-17,0),(17,-17,51)][i]
        cfg = initial+[(x,int(k>=[2,1,1,0,2,2,2,2][i])) for k,x in enumerate(rest)]
        point = [(2,d,e),(2,e,eb),(d,e,0),(e,eb,0),(eb,d,0),
                 (eb,d,2),(eb,e,0),(eb,e,2)][i]
        tan = {2:(0,0,1,1,0,0),3:(0,rb,1,0,0,0),
               4:(0,e-1,r,e,0,0),6:(0,rb,1,0,0,0)}
        base = 0 if i<4 else 3
        if i==2:
            rb = 1
    v = tuple(x for t in point for x in (t,rb*conjugate(t)))
    w = tan.get(i)
    test(v[0] and (not w or (not w[0] and any(w))), 'projective directions')
    return cfg,v,w,base


def mul(A,x):
    a,b,c,d = A
    u,v = x
    return (a*u+b*v,c*u+d*v)


def adj(A):
    a,b,c,d = A
    return d,-b,-c,a


def det(A):
    a,b,c,d = A
    return a*d-b*c


def dot(L,x):
    return L[0]*x[0]+L[1]*x[1]


def table(cfg, roots):
    # Entries of the matrix for frequency j, then each placement's
    # contribution to the array in row-major order.
    terms, matrices, left, right = {},{},{},{}
    for j in range(102):
        parts = [(2*h+(h^rev), k-2,h,roots[((-1)**h*j*a)%102])
                 for k,(a,rev) in enumerate(cfg) for h in (0,1)]
        M = [0]*4
        for r,_,_,weight in parts:
            M[r] += weight
        terms[j] = [(r,k,h,b) for r,k,h,b in parts if k>=0]
        matrices[j] = M
        zero = not det(M) if roots is Z else det(M)%P==0
        if zero:
            a,b,c,d = M
            nz = lambda v: bool(v) if roots is Z else v%P!=0
            test(any(map(nz,M)), ('zero matrix',j))
            left[j] = (-c,a) if nz(a) or nz(c) else (-d,b)
            right[j] = (-b,a) if nz(a) or nz(b) else (-d,c)
            test(not any(map(nz,mul(M,right[j]))), ('right',j))
            test(not any(map(nz,mul((a,c,b,d),left[j]))), ('left',j))
    return matrices,terms,left,right


def evaluate(data, x, tasks):
    M,terms,left,right = data

    @lru_cache(None)
    def step(j,p,q):
        T = [0]*4
        for k,l,h,a in terms[j%102]:
            for _ in range(p):
                a = a*x[2*l+h]
            for _ in range(q):
                a = a*x[2*l+1-h]
            T[k] += a
        return T

    vals = {}
    for tag,j,delta in tasks:
        test(-2<=delta<=2, (tag,j,delta))
        k = (j+delta)%102
        if tag=='moment':
            test(j not in left,j)
            v = mul(adj(M[j]),(1,1))
        elif tag=='boundary':
            a,b,c,d = M[j]
            if type(a)==int:
                test((a-c)%P==(b-d)%P==0 and a%P,'boundary')
            else:
                test(not (a-c) and not (b-d) and a,'boundary')
            v = (1,0)
        else:
            v = right[j]
        if abs(delta)==1:
            result = mul(step(j,int(delta>0),int(delta<0)),v)
        else:
            # Degree two, clearing all denominators. Pure powers
            # carry 1/2, a mixed term has the two ordered paths.
            p,q = 1+delta//2,1-delta//2
            result = mul(step(j,p,q),v)
            den = 2 if delta else 1
            for a,b in ((1,0),(0,1)):
                if p<a or q<b:
                    continue
                f = (j+a-b)%102
                test(f not in left, ('singular intermediate',f))
                path = mul(step(j,a,b),v)
                path = mul(adj(M[f]),path)
                path = mul(step(f,p-a,q-b),path)
                D = det(M[f])
                result = tuple(t*D-z*den for t,z in zip(result,path))
                den = D*den
        vals[tag,j,delta] = dot(left[k],result)
    step.cache_clear()
    return vals


def setup(mirror,i,base,data):
    def diff(k,j):
        return (k-j+51)%102-51
    singular = set(data[2])
    blocks = {l:((6*l+base-1)%102,(6*l+base+1)%102) for l in range(17)}
    extra = ({34,68} if i==0 else {17,85}) if mirror and i<2 else set()
    test(singular==extra.union(*blocks.values()),('spectrum',singular))
    regular = {l for l,ends in blocks.items()
               if all((j+s)%102 not in singular for j in ends for s in (1,-1))}
    test(len(regular)==17-len(extra),regular)
    basic = [('moment',0,1 if not base else 2),('moment',51,2 if not base else 1)]
    if base and not (mirror and i==1):
        basic.append(('moment',85,1))  # -17 is 1 mod 6
    block = {l:[('block',j,diff(k,j)) for j,k in product(ends,repeat=2)]
             for l,ends in blocks.items() if l in regular}
    # Record both orientations of one adjacent pair, each with its mirror.
    first = []
    off = []
    if extra:
        j, = [t for t in singular if t%6==1 and (t+1)%102 in singular]
        first = [[('edge',a,s),('edge',-a%102,-s)] for a,s in ((j,1),(j+1,-1))]
        off = [('block',j,diff(k,j)) for l in blocks if l not in regular
               for j,k in product(blocks[l],repeat=2) if k!=j]
    test(all(a[2] in (-2,0,2) for a in off),off)
    boundary = []
    if mirror and not base:
        for j in (17,85):
            l, = [l for l in regular if j in blocks[l]]
            boundary.extend(('boundary',j,diff(k,j)) for k in blocks[l])
    def reflect(l):
        return (-l-base//3)%17
    test({reflect(l) for l in regular}==regular, 'symmetry')
    systems = []
    for k in range(len(first)+1):
        # Every set of zero blocks contains a symmetric minimal choice.
        count = len(regular)-(len(singular)-28-2*k)
        subsets = {frozenset((*s,*map(reflect,s)))
                   for s in combinations(sorted(regular),count)}
        minimal = [s for s in subsets if not any(t<s for t in subsets)]
        for allowed in combinations(range(len(first)),k):
            equations = basic+[key for u,V in enumerate(first) if u not in allowed for key in V]
            for s in sorted(minimal,key=sorted):
                v = equations+[key for l in sorted(s) for key in block[l]]
                if count==1 and len(s)==1:
                    v = v+off
                systems.append((k,allowed,s,v))
    complete = basic+[key for l in sorted(regular) for key in block[l]]+boundary
    return systems,complete,boundary


def monomials(d):
    return list(combinations_with_replacement(range(6),d))


CUBES = {m:j for j,m in enumerate(monomials(3))}


def rows(data,tasks):
    # Polarization on the six basis vectors and their pairwise sums.
    values = {}
    for d in (1,2):
        for m in monomials(d):
            if d==2 and m[0]==m[1]:
                continue
            x = tuple(m.count(i) for i in range(6))
            values[m] = evaluate(data,x,tasks)
    prepared = {}
    for key in tasks:
        degree = 1 if abs(key[2])==1 else 2
        poly = []
        for m in monomials(degree):
            if degree==1 or m[0]==m[1]:
                c = values[m[:1]][key]
            else:
                c = values[m][key]-values[m[:1]][key]-values[m[1:]][key]
            if c%P:
                poly.append((m,c%P))
        prepared[key] = []
        if poly:
            for a in monomials(3-degree):
                row = [0]*56
                for b,c in poly:
                    row[CUBES[tuple(sorted(a+b))]] = c
                prepared[key].append(row)
    return prepared


def check_span(exact,prepared,systems):
    # In mirror cases 6 and 7 the two boundary moments require all four
    # entries of the relevant block to vanish. For each relative entry
    # compute its span over Q(zeta), then bound the rank of *every*
    # candidate zero subset from below by reduction. No width estimate.
    block = [k for k in prepared if k[0]=='block']
    values = {}
    for m in monomials(1)+monomials(2):
        if len(m)==2 and m[0]==m[1]:
            continue
        values[m] = evaluate(exact,tuple(m.count(i) for i in range(6)),block)
    groups = [(1,0),(1,-2),(5,0),(5,2)]
    dimensions = []
    for start,diff in groups:
        part = [key for key in block if key[1]%6==start and key[2]==diff]
        test(len(part)==17,len(part))
        basis = {}
        for key in part:
            row = [values[a,][key] if a==b else
                   values[a,b][key]-values[a,][key]-values[b,][key]
                   for a,b in monomials(2)]
            # Fraction-free row elimination over Z[zeta], within a field.
            for j,y in enumerate(row):
                if y:
                    if j not in basis:
                        basis[j] = row
                        break
                    prev = basis[j]
                    row[j:] = [u*prev[j]-y*v for u,v in zip(row[j:],prev[j:])]
        for _,_,_,eq in systems:
            # The same degree-one monomial multiplies each quadratic,
            # an injective linear operation.
            r = rank(prepared[k][0][:] for k in part if k in eq and prepared[k])
            test(r==len(basis),('span',start,diff,r,len(basis)))
        dimensions.append(len(basis))
    return dimensions


def rank(rows):
    basis = {}
    for row in rows:
        for k,y in enumerate(row):
            if not y:
                continue
            if k in basis:
                row[k:] = [(a-y*b)%P for a,b in zip(row[k:],basis[k])]
            else:
                inv = pow(y,-1,P)
                basis[k] = [(a*inv)%P for a in row[k:]]
                break
    return len(basis)


def run(mirror,i):
    cfg,v,w,base = config(mirror,i)
    exact,mod = table(cfg,Z),table(cfg,modZ)
    test(set(exact[2])==set(mod[2]),(mirror,i,'bad reduction'))
    for j in exact[2]:
        test(all(bool(a)==bool(b%P) for a,b in zip(exact[0][j],mod[0][j])),
             ('rank-one pivot',mirror,i,j))
    systems,complete,boundary = setup(mirror,i,base,exact)
    tasks = sorted(set(complete).union(*(V for _,_,_,V in systems)))
    f = evaluate(exact,v,tasks)
    if w:
        g = evaluate(exact,w,tasks)
        together = evaluate(exact,tuple(a+b for a,b in zip(v,w)),tasks)
        df = {k:g[k] if abs(k[2])==1 else together[k]-f[k]-g[k] for k in tasks}
    prepared = rows(mod,tasks)
    def measure(eq):
        return rank(a[:] for k in eq for a in prepared[k])
    def expected(eq):
        if any(f[k] for k in eq):
            return 56
        if w and not any(df[k] for k in eq):
            return 54
        return 55
    whole = measure(complete)
    test(whole==expected(complete)==55-int(bool(w)), (mirror,i,'full',whole))
    if mirror and i in (6,7):
        dim = check_span(exact,prepared,systems)
        print('mirror',i,'spans',dim)
        test(len(boundary)==4,boundary)
    counts = Counter()
    for k,allowed,s,eq in systems:
        if mirror and i in (6,7):
            eq = eq + boundary
        r = measure(eq)
        counts[k,r] += 1
        test(r==expected(eq),('rank',mirror,i,k,allowed,sorted(s),r,expected(eq)))
    print('mirror' if mirror else 'rotation',i,'regular',whole,
          'systems',len(systems),'by (k, rank)',dict(counts),flush=True)
    return Counter({r:sum(n for (_,j),n in counts.items() if j==r) for r in range(54,57)})


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--second',action='store_true',help='use 61609 rather than 61507')
    if parser.parse_args().second:
        P,u = 61609,28016
        modZ = reduce_roots(P,u)
    print('prime',P,'primitive root of order 102',u)
    total = Counter()
    for side in (False,True):
        for i in range(8):
            total.update(run(side,i))
    test(sum(total.values())==1596,total)
    print('verified',sum(total.values()),'cubic systems',dict(total))

