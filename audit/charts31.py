"""Check the two tables of small-translation charts against final-stage logs.

Only tests angular containment of the incoming unsplit bands, the enumeration
of the auxiliary sign branches and one short-cycle inequality. It does not
check the five-dimensional exclusion, ordinary fallback search or subboxes.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
F = 1 << 20
SIGNS = {-1,1}


def expected(p):
    # Independent transcription of the tables in the two 归一化.md files.
    if p == 23:
        for j,a,b,ts,g,axis in (
                (0,5,10,[0,2,4],7,12), (0,4,7,[-4],10,0), (0,1,12,[0,2],14,12),
                (0,1,13,[4],10,0), (1,5,10,[1,3],6,0), (2,10,10,[23],8,13),
                (2,4,7,[-5,-3],8,0), (2,3,8,[-3],9,0)):
            m = 1024 if j == 1 or a == 3 else 2048
            sign = 1 if (a,b) == (1,12) else -1 if a == b or (j,a) == (0,5) else 0
            for t,e in product(ts, {axis,-axis}):
                small = j == 0 and t == 2
                flags = {(0,0,0,0)}
                if small:
                    flags = {(s,0,0,0) for s in SIGNS}
                    if a == 1 and e == 12:
                        flags = set(product(SIGNS,SIGNS,SIGNS,[0,1]))
                yield (j,a,b,t,2048,m,g,e,sign), flags, small
    else:
        for j,a,b,ts,signs in (
                (0,1,13,[-1,1],SIGNS), (0,2,14,[1],SIGNS), (0,2,14,[3],[1]),
                (0,1,16,[3,5],[1]), (0,3,16,[5,7],[-1]), (0,5,11,[-1,1],[1]),
                (1,1,16,[2,4],[1]), (1,2,14,[0,2,4],[1])):
            for t,s,axis in product(ts,signs,SIGNS):
                e = axis * (j+15)
                n,m,g = 8192,4096,5
                if a == 1 and b == 13 and e == 15 and s == 1:
                    n = 4096
                if a == 2 and s == -1:
                    g = 4
                if (a,b) == (1,16):
                    n,m,g = 16384,(4096 if j and t == 4 else 8192),14
                if a == 3:
                    g = 6
                if a == 5:
                    g = 7
                yield (j,a,b,t,n,m,g,e,s), SIGNS, True


def verified(p):
    seen = defaultdict(set)
    for line in (ROOT/f'audit/31/end{p}.log').read_text().splitlines():
        r = line.split()
        if p == 23:
            if len(r) != 18 or not r[0].isdigit():
                continue
            _,j,a,b,t,n,m,g,e,y,c,z,inner,*counts = map(int,r)
            flags = y,c,z,inner
            sign = 1 if (a,b) == (1,12) else -1 if a == b or (j,a) == (0,5) else 0
        else:
            if not line.startswith('chart '):
                continue
            _,j,d,neg,a,b,t,n,m,g,e,flags,sign,s2,*counts = map(int,r[1:])
            assert d == 13 and neg == (e < 0) and sign == s2
        key = j,a,b,t,n,m,g,e,sign
        assert len(counts) == 5 and counts[-1] == 0 and flags not in seen[key]
        seen[key].add(flags)
    table = list(expected(p))
    assert len(seen) == len(table) and seen == {k:v for k,v,_ in table}
    print(p, 'charts', len(seen), 'sign branches', sum(map(len,seen.values())))
    return [(k,small) for k,_,small in table]


def covers(p, key, vertices, pair, ell, gap, left, right):
    j,a,b,t,n,m,g,e,sign = key
    if pair != (j, (9 if j == 2 else 10) if p == 23 else 13):
        return False
    if (e and (ell-e) % (2*p)) or 2*gap > g:
        return False
    if not any(Q(t,2) + i*p - Q(1,m) <= left <= right <= Q(t,2) + i*p + Q(1,m)
               for i in (-1,0,1)):
        return False
    for x,y in vertices:
        if max(abs(x-a),abs(y-b)) > Q(1,n) or min(sign*(x-a),sign*(y-b)) < 0:
            return False
        if p == 29 and b != 16 and b*x != a*y:
            return False
    return True


def scan(p, folder, stage):
    charts = verified(p)
    root = ROOT/'复核记录'/folder
    forms = {}
    for line in (root/'mixed/forms.txt').read_text().splitlines():
        row = line.split()
        j,d,k,ell = map(int,row[:4])
        forms[j,d,k] = ell, list(map(int,row[4:row.index('Y')]))
    total = Counter()
    remaining = []
    for row in (root/stage).read_text().splitlines():
        head, body = row.split(' open ')
        j,d,k = map(int,head.split())
        raw, tail = body.split(' T ')
        dim,gap,*coords = map(int,raw.split())
        vs = [(Q(x,z),Q(y,z)) for x,y,z in zip(*[iter(coords)]*3)]
        ell, xs = forms[j,d,k]
        for lo,hi in zip(*[iter(map(int,tail.split()))]*2):
            candidates = [s for key,s in charts if covers(p,key,vs,(j,d),ell,Q(gap,F),Q(lo,F),Q(hi,F))]
            if candidates:
                assert xs == list(range(ell-d,ell+d+1,2))
            else:
                remaining.append((j,d,k,lo,hi))
            total['other' if not candidates else 'small' if all(candidates) else 'full'] += 1
    assert sum(total.values()) == (402 if p == 23 else 154)
    assert remaining == ([(2,9,1,698253,715759)] if p == 23 else [])
    print(p, 'unsplit angle containment', sorted(total.items()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    scan(23,'二十三边形','integrated/stage15.txt')
    scan(29,'二十九边形','quarter/stage17.txt')
    cycles = [(r,s) for r,s in product(range(30),repeat=2)
              if 1 <= r+s <= 29 and r-16*s in {-87,-58,-29,0}]
    assert cycles and all(3*s <= 2*r <= 32*s for r,s in cycles)
    print('29 cycle pairs', cycles)
