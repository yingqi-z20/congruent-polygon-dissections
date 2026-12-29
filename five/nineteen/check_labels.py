"""Exact checks of the integer certificates on the 19 by 6 group.

The LP used to guess weights is unnecessary. For each of the nominal
ranges, expand the three-row incidence of every permitted signed column
without calling the C++ region or local search code.
"""
from pathlib import Path
import re

data = Path(__file__).with_name('weights.inc').read_text()
values = list(map(int, re.findall(r'-?\d+', data)))
size = 4+19*6
assert len(values) == 12*size
seen = set()
total = 0
for t in range(0, len(values), size):
    a,b,lo,hi,*prices = values[t:t+size]
    assert (a,b,lo,hi) not in seen and 0<=hi-lo<19
    seen.add((a,b,lo,hi))
    banned = {k % 19 for k in range(lo,hi+1)}
    count = 0
    minimum = None
    contacts = 0
    for sign in (1,-1):
        for q in range(19):
            # P at q, M at q; the Q position for M is -q.
            if sign*q % 19 in banned:
                continue
            for r in range(6):
                rows = [(-sign,q,r), (sign,q+sign*a,r+sign), (sign,q-sign*b,r-sign)]
                rows = [(color,k % 19,h % 6) for color,k,h in rows]
                if any(k==0 and h!=0 for _,k,h in rows):
                    continue
                score = sum(color*prices[19*h+k] for color,k,h in rows)
                required = sum(color==1 and k==0 for color,k,_ in rows)
                assert score>=required,(a,b,lo,hi,sign,q,r,rows,score)
                minimum = min(score-required,minimum) if minimum is not None else score-required
                count += 1
                contacts += required
    assert count>0
    total += count
    print(a,b,lo,hi,'columns',count,'root choices',contacts,'minimum slack',minimum)
print('tables',len(seen),'columns',total)
