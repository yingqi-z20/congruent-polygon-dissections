"""Exact sanity check of the two triangular-lattice identities on finite cyclic groups.
This check is separate from their proofs and has no role in bounding the order.
"""
from collections import Counter
from math import gcd
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]/'oddsmall'))
from verify_span import orbits

if not __debug__:
    raise RuntimeError('assertions required')


def solutions(h, angles):
    # Each output site has two rows, filled on both sides or left empty.
    columns = []
    for d in (1,-1):
        for k in range(h):
            columns.append(tuple(2*((k+d*i)%h)+(d<0) for i in angles))
    columns += [(2*i,2*i+1) for i in range(h)]
    rows = [0]*(2*h)
    for j, col in enumerate(columns):
        for i in col:
            rows[i] |= 1<<j
    bits, block = [], []
    for col in columns:
        incoming = 0
        for i in col:
            incoming |= rows[i]
        bits.append(sum(1<<i for i in col))
        block.append(incoming)

    def visit(free, use, mask):
        if not free:
            yield tuple({i for i in range(h) if use >> (i+j*h) & 1} for j in (0,1))
            return
        t, score = free, 5
        while t:
            z = t & -t
            b = rows[z.bit_length()-1]&mask
            if b.bit_count() < score:
                best,score = b,b.bit_count()
                if score<2:
                    break
            t -= z
        while best:
            z = best & -best
            j = z.bit_length()-1
            yield from visit(free ^ bits[j],use | z,mask & ~block[j])
            best -= z
    yield from visit((1<<(2*h))-1,0,(1<<(3*h))-1)


def check(h, angles, P, M):
    a = sorted(angles, key=lambda x:x%3)
    assert [x%3 for x in a] == [0,1,2] and h%3 == 0 and gcd(*a,h) == 1
    L = Counter((j+i)%h for i in a for j in P)
    assert L == Counter((j-i)%h for i in a for j in M)
    assert all(n == 1 for n in L.values())
    S = {j for j in P if all((j+2*i)%h in M for i in a)}
    T = {j for j in M if all((j-2*i)%h in P for i in a)}
    D = [{j for j in P if (j+sum(a)-i)%h in M} for i in a]
    m = len(S)
    assert m == len(T)
    assert sum(map(len,D))+m == len(P)
    l = [2*m+3*len(d) for d in D]
    assert sum(l[i]*l[(i+1)%3] for i in range(3)) == 3*h*m
    if not P:
        return 'empty'
    if not m:
        i, = [i for i in range(3) if D[i]]
        assert M == {(j+sum(a)-a[i])%h for j in P}
        assert P == {(j+3*a[i]-sum(a))%h for j in P}
        return 'straight'
    for group in (P,M,S,T):
        assert all(sum(j%3==q for j in group)*3 == len(group) for q in range(3))
    assert 4*len(P) <= h
    assert (4*len(P)==h) == (sum(bool(d) for d in D)<=1)
    d = [tuple(3*sum((j+i)%3==q for j in D[i])-len(D[i]) for q in range(3)) for i in range(3)]
    assert d[0]==d[1]==d[2]
    return 'branched'


def example():
    h, a = 63,(0,4,32)
    P = {0,37,38,39,44,45,46,47,52,53,54,55,60,61,62}
    M = {0,1,6,7,8,45,46,47,48,53,54,55,56,61,62}
    assert check(h,a,P,M) == 'branched'
    assert min(P-{0})*2 > h
    print('large one-sided gap', min(P-{0}), '/', h)


if __name__ == '__main__':
    example()
    limit = int(sys.argv[1]) if len(sys.argv)>1 else 48
    total = Counter()
    for h in range(3, limit+1, 3):
        reps = ([(1,2)] if h<=24 else []) + orbits(h)
        hist = Counter()
        for x,y in reps:
            a = (0,x,y)
            for P,M in solutions(h,a):
                hist[check(h,a,P,M)] += 1
        total.update(hist)
        print(h, len(reps), *[hist[k] for k in ('empty','straight','branched')],flush=True)
    print(total)
