"""Check supplied small-angle weight rows and the 361 stated terminal boxes.

Does not regenerate the earlier intermediate boxes. The project's complete
replay (including discovery of this set) is five/prime/mixed/halfphase/low.sh.
"""
from collections import Counter, defaultdict
import os
from pathlib import Path
import subprocess as sp
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT/'five/prime/mixed/halfphase'
DATA = ROOT/'复核记录/素数边/半圈相位'


def weights(exe, name, lower):
    data = (DATA/(name+'.txt')).read_text().splitlines()
    checked = sp.run([exe], text=True, capture_output=True,
                     input='\n'.join(data)+'\n',check=True)
    print(name, checked.stderr.strip(), flush=True)
    intervals = defaultdict(list)
    records = checked.stdout.splitlines()
    assert len(data) == len(records) == (16201 if lower == 3200 else 361)
    for src,rec in zip(data,records):
        raw = list(map(int,src.split()))
        i,j,t,sign,d,limit,l,r = map(int,rec.split())
        assert raw[:6] == [i,j,t,sign,d,limit] and raw[9:11] == [l,r]
        assert d in {256,512,1024,2048,4096,8192} and sign in {-1,1}
        assert 0 <= i < d//32 and 0 <= j < d and 0 <= t < d
        assert limit <= max(lower,d//(i+1)) and l <= r
        intervals[d,i,j,t,sign].append((l,r))
    for (d,i,j,t,sign),pieces in intervals.items():
        k = max(lower,d//(i+1))
        radius = -(-(13*65536)//(2*k))
        end = -radius
        for a,b in sorted(pieces):
            assert a <= end
            end = max(end,b)
        assert end >= radius
    print('interval groups', sorted(Counter(key[0] for key in intervals).items()),flush=True)
    return intervals


def check(folder):
    opts = [os.environ.get('CXX','c++'),'-std=c++17','-O3','-DAUDIT',
            '-fsanitize=undefined','-fno-sanitize-recover=all']
    for name in ('gamma','progress'):
        sp.run([*opts,SRC/(name+'.cpp'),'-o',folder/name],check=True)
    ordinary = weights(folder/'gamma','小角权重',3200)
    high = weights(folder/'gamma','小角高阶',65536)
    assert len(high) == 361 and not (set(high)&set(ordinary))
    assert all(d==8192 and s==-1 for d,_,_,_,s in high)
    rows = ''.join(f'{a} {b} {z} 1 0 0\n' for _,a,b,z,_ in sorted(high))
    result = sp.run([folder/'progress','8192','10','1024','2000','65536'],
                    input=rows,text=True,capture_output=True,check=True)
    print('h<=65536 I=0 e=-1',result.stderr.strip(),flush=True)
    assert not result.stdout and result.stderr.startswith('361 checks ') and result.stderr.rstrip().endswith(' 0 limits')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    with TemporaryDirectory() as d:
        check(Path(d))
