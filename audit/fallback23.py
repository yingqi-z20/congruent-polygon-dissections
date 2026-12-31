"""Run the lone unmatched p=23 band directly, with chart lookup disabled.

This uses the existing geometric code, at stage 16 settings, in a fresh
temporary build. Split the segment explicitly, leaving the direction interval unchanged.
"""
import os
from pathlib import Path
import re
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT/'five/twentythree'
sys.path.insert(0, str(SRC))
import focus
import shear
import integral


def main(tmp):
    folder = ROOT/'复核记录/二十三边形'
    row, = [s for s in (folder/'integrated/stage15.txt').read_text().splitlines()
            if s.startswith('2 9 1 open ') and s.endswith(' T 698253 715759')]
    cxx = os.environ.get('CXX','c++')
    opts = ['-O3','-std=c++17','-ffp-contract=off','-Wall','-Wextra','-D_GLIBCXX_ASSERTIONS',
            '-fsanitize=undefined','-fno-sanitize-recover=all']
    sp.run([sys.executable,'-B',SRC/'derive.py',tmp/'base'],check=True)
    a = focus.build(tmp/'base/p23',tmp/'focus')
    b = shear.build(a,tmp/'shear')
    c = integral.build(b,tmp/'weights',cxx,opts,[folder/'积分权重.txt',folder/'积分补表.txt'])
    if 'chart(' in (c/'orbit.hpp').read_text() or (c/'charts.inc').exists():
        raise ValueError('Unexpected chart lookup')
    exe = tmp/'single'
    sp.run([cxx,*opts,'-I',c,'-I',SRC,SRC/'integrated.cpp','-o',exe],check=True)
    args = '2 9 2048 15 16 1900 3600 1 0 20 resume'.split()
    # The last sweep splits on 24a=23. Instead of using that code, feed
    # both relative interiors and the exact point as three separate jobs.
    head, angles = row.split(' T ')
    j,d,k,_,dim,gap,*coords = head.split()
    if (j,d,k,dim) != ('2','9','1','1') or len(coords) != 6:
        raise ValueError(head)
    left, right = [list(map(int,t)) for t in (coords[:3],coords[3:])]
    mid = [23,299,24]
    if any(2*(y-x) != 23*z or z <= 0 for x,y,z in [left,mid,right]):
        raise ValueError('Wrong line')
    if (24*left[0]-23*left[2])*(24*right[0]-23*right[2]) >= 0:
        raise ValueError('Cut is not interior')
    print('input',row,flush=True)
    for region in [[left,mid],[mid],[mid,right]]:
        values = ' '.join(str(x) for v in region for x in v)
        record = f'open {len(region)-1} {gap} {values} T {angles}\n'
        print('checking',record,end='',flush=True)
        p = sp.run([exe,*args],input=record,text=True,capture_output=True)
        print(p.stdout,end='')
        if p.returncode or p.stderr or not re.fullmatch(
                r'scan 2 9 idx 1 forms 1 jobs 1 domains \d+ trials \d+ nodes \d+ probes \d+ over 0 open 0 cpu [\deE+.-]+\n',p.stdout):
            raise ValueError((p.returncode,p.stderr,p.stdout))


if __name__ == '__main__':
    with TemporaryDirectory() as d:
        main(Path(d))
