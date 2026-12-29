"""Read the angular logs and independently assign the last records to the published tests.
Standard library only. No geometric search or SMT calls.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import gcd
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError('Keep assertions enabled')
ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / '复核记录/十七边形'
UNIT = 2**20


def bands():
    lanes = defaultdict(list)
    for line in (ROOT/'five/cover.tsv').read_text().splitlines():
        n, j, t, lo, hi, *_ = map(int, line.split())
        if n == 17:
            assert lo < hi
            lanes[j,t].append((lo,hi))
    assert set(lanes) == {(j,b) for j in range(1,17) for b in (0,2)}
    for lane in lanes.values():
        assert lane[0][0] == -(2**32) and lane[-1][1] == 2**32
        assert all(a[1] == b[0] for a,b in zip(lane,lane[1:]))
    assert sum(map(len,lanes.values())) == 2535
    print('17 rotation: 32 groups, 2535 contiguous intervals')

    ap = {}
    for line in (DATA/'ap/ap.txt').read_text().splitlines():
        m = re.fullmatch(r'n=17 h=(\d+) step=(\d+) beta=(\d+) v=(\d+)/16 boxes=(\d+) '
                         r'certificates=(\d+)((?: \d+:\d+/\d+)+)', line)
        assert m, line
        h, s, b, j, leaves, made = map(int,m.groups()[:6])
        hits = details(m[7].split())
        assert sum(hits.values()) == made and 0 < made <= leaves
        assert (10 in hits) == (h <= 18)
        key = (h,s,b,j)
        assert key not in ap
        ap[key] = leaves
    expected = {(h,s,b,k) for h in range(9,51) if h % 3 == 0
                for s in range(1,h) if 2*s < h and gcd(s,h) == 1
                for b in (0,1) if not b or h % 6 == 0 for k in range(16)}
    assert set(ap) == expected and len(ap) == 1952 and sum(ap.values()) == 614342521
    print('17 AP:', len(ap), 'bands,', sum(ap.values()), 'leaves. Largest', max(ap,key=ap.get), max(ap.values()))

    h3 = (DATA/'fixed/h3.txt').read_text().splitlines()
    assert len(h3) == 32
    total = 0
    for k in range(16):
        m = re.fullmatch(rf'n=17 v={k}/16 boxes (\d+) +certificates (\d+) +cpu [0-9.]+',h3[2*k])
        assert m and int(m[1]) > 0 and int(m[2]) == sum(details(h3[2*k+1].split()).values())
        assert (DATA/f'fixed/raw/h3_{k}.txt').read_text().splitlines() == h3[2*k:2*k+2]
        total += int(m[1])
    assert total == 5800966
    print('17 H3: 16 bands,', total, 'leaves')
    rows = (DATA/'offset/offset.txt').read_text().splitlines()
    assert len(rows) == 384
    offset = [0,0]
    extra = 0
    for index, (head, body) in enumerate(zip(rows[::2],rows[1::2])):
        m = re.fullmatch(r'n=17 beta=([01]) a=(\d+)/(\d+) leaves=(\d+) made=(\d+) unresolved=0 cpu [0-9.]+',head)
        assert m, head
        b,j,num,leaves,made = map(int,m.groups())
        assert num == [64,128][b] and leaves > 0
        assert index == 64*b+j and 0 <= j < num
        tag,dual,*rest = body.split()
        assert tag == 'dual' and 0 <= int(dual) <= leaves
        hits = details(rest)
        # The centroid test in offset/cover.cpp calls add(...,1) without
        # increasing visits[1]. The log prints only kinds with nonzero visits.
        surplus = made-sum(hits.values())
        assert not surplus or (b == 0 and 1 not in hits and surplus > 0)
        extra += surplus
        offset[b] += leaves
    assert offset == [80420519,355067565] and extra == 1443
    print('17 offset: 64 + 128 bands,', *offset, 'leaves, unlisted kind 1 hits',extra)
    print('17 AP + H3 + offset:', len(ap)+16+len(rows)//2, 'bands,',sum(ap.values())+total+sum(offset),'leaves')


def details(terms):
    hits = {}
    for term in terms:
        k,a,b = map(int,re.fullmatch(r'(\d+):(\d+)/(\d+)',term).groups())
        assert k not in hits and 0 <= a <= b
        hits[k] = a
    return hits


def classify(line):
    domain, directions = line.split(' T ')
    j,d,idx,tag,dim,g,*raw = domain.split()
    j,d,dim,g = int(j),int(d),int(dim),Q(int(g),UNIT)
    assert tag == 'open' and len(raw) % 3 == 0 and dim == min(2,len(raw)//3-1)
    points = [(Q(int(x),int(h)), Q(int(y),int(h))) for x,y,h in zip(raw[::3],raw[1::3],raw[2::3])]
    t = [Q(int(x),UNIT) for x in directions.split()]
    assert t and len(t)%2 == 0 and all(x<y for x,y in zip(t,t[1:]))
    intervals = list(zip(t[::2],t[1::2]))

    def box(a,b,denom):
        return all(max(abs(x-a),abs(y-b))*denom <= 1 for x,y in points)

    def near(denom,*centres):
        # Each entire closed direction interval must fit in one chart.
        return all(any(max(abs(l-c),abs(r-c))*denom <= 1 for h in centres
                       for c in [Q(h,2)-17,Q(h,2),Q(h,2)+17]) for l,r in intervals)

    if j > 0 and box(1,1,16):
        return 'cycle',intervals
    if j == 2 and d == 6:
        return 'strip',intervals
    if j in (5,7,9) or (j == 0 and all(2*(y-x)==17 and 2*x>=1 and 4*x<3 for x,y in points)):
        return 'axis',intervals
    if d == 7 and j == 0:
        if (g <= 6 and 20*t[0] >= 7 and 100*t[-1] <= 51 and
                all(1<x and 20*x<21 and 17<=2*y and 40*y<341 for x,y in points)):
            return 'wide',intervals
        if all(y==7*x and x>=1 and 500*x<503 for x,y in points):
            assert all((10*l>=1 and 100*r<=53) or (10*(17-r)>=1 and 100*(17-l)<=53) for l,r in intervals)
            return 'line',intervals
    if d == 7 and g <= 4 and j in (0,1):
        if j == 1 and ((box(3,5,128) and near(128,30,32)) or
                       (box(2,6,128) and near(128,0,32))):
            return 'ratio',intervals
        if j == 0:
            if box(2,6,128) and near(128,31,33) and all(x<=2 and y<=6 for x,y in points):
                return 'ratio',intervals
            if box(3,4,128) and near(128,29) and all(x>=3 and y>=4 for x,y in points):
                signs = {7*x-y-17 for x,y in points}
                # Relative interior: equality only on a proper face does not count.
                if min(signs) >= 0 or max(signs) <= 0:
                    if signs != {0}:
                        return 'ratio',intervals
                    if g <= 3 and box(3,4,1024) and near(256,29):
                        return 'pair34',intervals
            if g<=3 and box(3,5,1024) and near(256,31):
                return 'pair35',intervals
        if box(4,8,1024) and (near(256,3) if j==0 else near(256,2,4)):
            return 'chain',intervals
    return 'refine',intervals


def assign(folder,level):
    rows = Counter()
    bands = Counter()
    tail = []
    for line in (DATA/f'{folder}/stage{level}.txt').read_text().splitlines():
        name, intervals = classify(line)
        rows[name] += 1
        bands[name] += len(intervals)
        if name in ('pair34','pair35','chain','refine'):
            tail.append(line)
    if level == 7:
        assert tail == (DATA/'mixed/tail7.txt').read_text().splitlines()
        expected = dict(cycle=(1799,2687),wide=(582,1932),axis=(405,523),strip=(88,88),
                        line=(108,469),ratio=(228,325),pair34=(2,2),pair35=(46,46),chain=(8,14),refine=(6,6))
    else:
        expected = dict(ratio=(298,430),pair34=(2,2),pair35=(68,68),chain=(14,24))
    assert {k:(rows[k],bands[k]) for k in rows} == expected, (rows,bands)
    matched = {'wide','line','ratio','pair34','pair35','chain'}
    print('17',folder,level,'rows',rows.total(),'bands',bands.total(),'in SMT test domains',
          sum(rows[k] for k in matched),sum(bands[k] for k in matched))


def main():
    bands()
    assign('mixed',7)
    assign('grid',9)


if __name__ == '__main__':
    main()
