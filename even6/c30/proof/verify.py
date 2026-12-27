"""Verify the strict positive flow by exact endpoint cancellation in Z[V]."""
from field30 import *
from functools import cmp_to_key, lru_cache
from pathlib import Path

BASE = Path(__file__).resolve().parent

# The line of slope s at level h means x*conj(n)+conj(x)*n=h, n=NORMAL[s].
# Put every intersection in the same scaled copy M^{-1} Z[V].
RECIP = {}
M = 1
for i, u in NORMAL.items():
    for j, v in NORMAL.items():
        if i != j:
            p = product(bar(u), v)
            r, d = inverse(sub(p,bar(p)))
            RECIP[i,j] = r, d
            M = lcm(M, d)
for k, (r,d) in RECIP.items():
    RECIP[k] = scale(r, M//d)
UNIT = [scale(v,M) for v in U]


def intersection(a,b):
    i,h = a
    j,k = b
    assert i != j
    p = sub(product(h,NORMAL[j]), product(k,NORMAL[i]))
    return product(p, RECIP[i,j])


def mark(record, key, value):
    new = record.get(key,0)+value
    if new:
        record[key] = new
    else:
        record.pop(key, None)


def oriented(record, s, a, b, weight):
    mark(record, (s,a), weight)
    mark(record, (s,b), -weight)


def half(z):
    """Half-turn identifies z with -z in the source quotient."""
    return z if z >= ZERO else neg(z)


def target_key(z,k):
    # V^{-k} normalizes the slope. Use the even representative mod 15.
    return neg(z) if k%2 else z


def source_or_target(w, period, weight):
    rec = {}
    for p,q,(m,j) in boundary(w):
        a,b = (rot(scale(x,M),-j) for x in (p,q))
        if period==3:
            oriented(rec,(m,j%3),half(a),half(b),weight)
        else:
            oriented(rec,m,target_key(a,j),target_key(b,j),weight)
    return rec


def region(z):
    """For a point z/(2M) off the boundary, return X, Y, or outside."""
    if any(dot_sign(sub(z,scale(rot(L,j),2*M)),rot(N,j))>0 for j in range(30)):
        return 'out'
    def star(b):
        # The second largest projection must not exceed Re(b).
        return sum(dot_sign(sub(rot(z,-j),scale(b,2*M)),N)>0 for j in range(30))<=1
    return 'X' if star(A) and not star(B) else 'Y'


def edge_data(w,t):
    edges = []
    for a,b,s in boundary(w):
        p,q = sub(a,t),sub(b,t)
        h = dot2(p,NORMAL[s])
        assert h == dot2(q,NORMAL[s])
        x,y = scale(p,M),scale(q,M)
        edges.append((x,y,(s,h),{x,y}))
    return edges


def between(a,b,p):
    return dot_sign(sub(p,a),sub(p,b)) <= 0


def overlap():
    """Endpoint record of X intersect (Y-1), independently of the flow cells."""
    x,y = edge_data('X',ZERO),edge_data('Y',ONE)
    for a,b,line,Apts in x:
        for c,d,other,Bpts in y:
            if line[0] == other[0]:
                if line[1] == other[1]:
                    # These parallel segments are disjoint, including endpoints.
                    assert not any((between(a,b,c),between(a,b,d),between(c,d,a),between(c,d,b)))
                continue
            p = intersection(line,other)
            if between(a,b,p) and between(c,d,p):
                Apts.add(p)
                Bpts.add(p)
    rec = {}
    for edges, w, v in ((x,'Y',scale(ONE,2*M)), (y,'X',ZERO)):
        for a,b,(s,h),pts in edges:
            direction = sub(b,a)
            def compare(p,q):
                return dot_sign(sub(p,q),direction)
            pts = sorted(pts,key=cmp_to_key(compare))
            assert pts[0]==a and pts[-1]==b
            for p,q in zip(pts,pts[1:]):
                if region(add(add(p,q),v))==w:
                    oriented(rec,s,p,q,-1)
    return rec


def read_lines():
    lines = [None]
    with open(BASE/'lines.txt') as f:
        for row in f:
            m,k,*h = map(int,row.split())
            h = tuple(h)
            assert len(h)==8 and h==bar(h) and (m,k) in NORMAL
            lines.append(((m,k),h))
    return lines


def verify():
    check_parameters()
    lines = read_lines()
    @lru_cache(None)
    def vertex(i,j):
        assert 1<=i<len(lines) and 1<=j<len(lines)
        return intersection(lines[i],lines[j])
    legal = overlap()
    source = source_or_target('X',3,-1)
    with open(BASE/'weights.txt') as f:
        D = int(next(f))
        assert D>1
        target = source_or_target('Y',2,-D)
        low,high,n,total = D,0,0,0
        for row in f:
            fields = list(map(int,row.split()))
            weights,ids = fields[:10],fields[10:]
            assert len(ids)>=3 and sum(weights)==D
            assert min(weights)>=0 and max(weights)<D
            shifts = [(3*i,w) for i,w in enumerate(weights) if w]
            low = min(low, min(w for i,w in shifts))
            high = max(high, max(weights))
            total += len(shifts)
            n += 1
            # The oriented edge s goes from vertex(s-1,s) to vertex(s,s+1).
            pts = [vertex(min(ids[j-1],i),max(ids[j-1],i)) for j,i in enumerate(ids)]
            for j,i in enumerate(ids):
                a,b = pts[j],pts[(j+1)%len(pts)]
                m,k = lines[i][0]
                d = sub(b,a)
                assert all(cross_sign(d,sub(p,a))>0 for h,p in enumerate(pts)
                           if h!=j and h!=(j+1)%len(pts))
                u,v = rot(a,-k),rot(b,-k)
                oriented(source,(m,k%3),half(u),half(v),10)
                for e,wgt in shifts:
                    oriented(legal,(m,(k-e)%15),rot(a,-e),rot(b,-e),1)
                    delta = UNIT[(e-k)%30]
                    oriented(target,m,target_key(add(u,delta),k-e),target_key(add(v,delta),k-e),15*wgt)
    assert not source, ('source',len(source))
    assert not legal, ('support',len(legal))
    assert not target, ('target',len(target))
    print('cells',n,'positive entries',total,'numerators',low,high,'denominator',D)
    print('source, support and target endpoint records OK')


if __name__ == '__main__':
    verify()
