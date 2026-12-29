"""Verify all layers, including a single scalable template for unbounded u."""
from collections import defaultdict
from pathlib import Path
import json
from math import gcd
from net import main_grid, profile, Ring, Thin
from intervals import check_pi, I, raw, require, SCALE


def verify(ring, rows):
    thin = isinstance(ring, Thin)
    total = tail = count = 0
    events = defaultdict(lambda: [0,0])
    for row in rows:
        require(len(row)==5 and all(type(k) is int for k in row))
        b,f,s,t,weight = row
        require(weight > 0)
        ev,overhead = profile(ring,b,f,s,t)
        total += weight
        count += len(ev)
        tail += weight*overhead.hi
        for lo,hi,amt in ev:
            require(lo.lo>0 and lo.lo<=hi.hi and amt.lo>0)
            events[lo.lo][0] += weight*amt.hi
            events[hi.hi][1] += weight*amt.hi
    require(total > 0)
    current = 0 if thin else tail
    if thin:
        require(raw(tail,tail) < I('.99')*4*ring.D*total,'tail')
    else:
        events[0][0]+=0
    worst = considered = 0
    for pos,(add,sub) in sorted(events.items()):
        current += add
        if pos <= SCALE+ring.e.hi:
            q = raw(pos,pos)
            limit = ring.capacity(q)
            require(limit > 0)
            ratio = raw(current,current)/(limit*total)
            require(ratio < I('.999'),f'capacity exceeded at q={q}, ratio={ratio}')
            worst = max(worst,ratio.hi)
            considered += 1
        current -= sub
    require(current == (0 if thin else tail))
    if thin:
        worst = max(worst, (raw(tail,tail)/(4*ring.D*total)).hi)
    return count,considered,worst


def direct_examples():
    for m in (6,8,10,12,16,18,22,24,48,82):
        u = m-1
        for r in range(5,m//2+1,2):
            if any(r%p==0 for p in range(2,r)):
                continue
            if u%r == 0 or (u%3 == 0 and m < 4*r):
                continue
            e = r-1
            while gcd(e,m) > 1:
                e //= gcd(e,m)
            require(pow(-u,e,r) != 1, (m,r))


def main():
    check_pi()
    direct_examples()
    path = Path(__file__).with_name('weights.json')
    data = json.loads(path.read_text(encoding='utf8'))
    threshold, multiple = data['threshold'],data['multiple']
    require(threshold == 80 and multiple == 180)
    require(set(data['rows'])=={str(u) for u in range(3,threshold+1)})
    points = edges = lines = worst = 0
    for u in range(3,threshold+1):
        if u == threshold:
            ring = Thin(u,multiple)
        else:
            n = 4800 if u<=4 else 5400 if u<=8 else 5000+128*u
            ring = Ring(u,n)
        rows = data['rows'][str(u)]
        c,p,z = verify(ring,rows)
        edges += c
        points += p
        lines += len(rows)
        worst = max(worst,z)
        print(f'u {"=" if u<threshold else ">="} {u:2d}   a >= {ring.n:5d}'
              f'{" (at 80), then 180u" if u==threshold else ""}  {len(rows):3d} rows   charge <= {z/SCALE:.9f}',flush=True)
        ring.capacity.cache_clear()
        main_grid.cache_clear()
    print('total rows, intervals, breakpoints:',lines,edges,points)
    print(f'worst certified charge <= {worst/SCALE:.9f}')


if __name__ == '__main__':
    main()
