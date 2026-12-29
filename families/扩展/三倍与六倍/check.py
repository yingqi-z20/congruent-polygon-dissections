"""Recheck the a >= 3800 certificate, Python 3 standard library only."""
from pathlib import Path
import json
from collections import defaultdict
from intervals import I, raw, SCALE, require
from initial import check_initial, capacity, N, eps
from profiles import W, rho, h, profile


def verify(path):
    combos = json.loads(path.read_text(encoding='utf8'))
    events = defaultdict(lambda: [0,0])
    base = total = 0
    count = 0
    for row in combos:
        require(len(row)==5 and all(type(k) is int for k in row))
        b,f,s,k,t = row
        require(t>0)
        items,tail = profile(b,f,s,k)
        total += t
        count += len(items)
        base += t*tail.hi
        for lo,hi,amt in items:
            require(amt.lo>0 and lo.lo<=hi.hi and lo.lo>0)
            events[lo.lo][0] += t*amt.hi
            events[hi.hi][1] += t*amt.hi
    require(total > 0)
    require(W < '.00001' and W < h/10 and 32*rho < 1)
    # Closed interval endpoints. Capacity is nondecreasing in q.
    events[0][0]+=0
    current=base
    ratios=[]
    for pos,(arrival,departure) in sorted(events.items()):
        current += arrival
        if pos <= SCALE + eps.hi:
            q=raw(pos,pos)
            slack=capacity(q)
            ratio=raw(current,current)/(slack*total)
            require(ratio < '.999',f'capacity exceeded at q={q}, ratio={ratio}')
            ratios.append((ratio.hi,pos))
        current -= departure
    require(current==base)
    ratio,pos=max(ratios)
    print(f'valid for a >= {N}, {len(combos)} profiles, {count} support intervals, {len(ratios)} breakpoints')
    print(f'largest certified charge/capacity <= {ratio/SCALE:.9f} at projected distance {pos/SCALE:.9f}')
    print('The small modification terms are handled by the limiting estimate in the proof.')


if __name__ == '__main__':
    check_initial()
    verify(Path(__file__).with_name('weights.json'))
