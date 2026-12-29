"""Recheck the effect of the two extra columns at the first mixed stage.

The comparison itself need not be part of a proof. Both sides use the
same cells, direction intervals, executable options and resource limits.
"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from hashlib import sha256
from tempfile import TemporaryDirectory
import argparse
import os
from pathlib import Path
import subprocess as sp
from replay import ROOT, SCAN, check_row, require


def eligible(line):
    v = line.split(' T ')[0].split()
    j = int(v[0])
    pairs = list(zip(*[list(map(int,v[z::3])) for z in (6,7,8)]))
    b = max(Fraction(y,h) for x,y,h in pairs)
    d = min(Fraction(x+y,h) for x,y,h in pairs)
    return j>0 and b<j+1 and (18-j)*8 < 43*d


def split(path):
    data = {}
    for line in path.read_text().splitlines():
        j,d,i,row = line.split(' ',3)
        require(i=='-1', 'not a first stage file')
        check_row(row)
        if eligible(line):
            data.setdefault((int(j),int(d)),[]).append(row)
    for key,rows in sorted(data.items()):
        for start in range(0,len(rows),20):
            yield key,rows[start:start+20]


def runs(exe, key, rows):
    j,d = key
    cmd = [exe,str(j),str(d),'16','3','0','32','175','-1','0','6','resume']
    p = sp.run(cmd,input=''.join(s+'\n' for s in rows),text=True,capture_output=True)
    require(not p.stderr and p.returncode in (0,1),key,p.stderr[:250])
    lines = p.stdout.splitlines()
    stat = SCAN.fullmatch(lines[-1])
    require(stat and int(stat[5])==len(rows) and int(stat[11])==len(lines)-1
            and p.returncode==int(len(lines)>1),key,lines[-1])
    selected = {}
    for line in lines[:-1]:
        check_row(line)
        name = line.split(' T ')[0]
        require(name not in selected, key,name)
        selected[name] = line
    return selected


def compare(args):
    inp = set()
    base = set()
    new = set()
    for path,group in zip(args,(inp,base,new)):
        for row in path.read_text().splitlines():
            j,d,i,data = row.split(' ',3)
            if group is inp and not eligible(row):
                continue
            check_row(data)
            key = (int(j),int(d),data.split(' T ')[0])
            require(i=='-1' and key not in group,key)
            group.add(key)
    require(base<=inp and new<=inp, 'changed cells')
    print('input SHA256',sha256(args[0].read_bytes()).hexdigest())
    print('J d input control word controlOnly wordOnly')
    keys = sorted({k[:2] for k in inp})
    counts = [Counter(k[:2] for k in g) for g in (inp,base,new,base-new,new-base)]
    for k in keys:
        print(*k,*(c[k] for c in counts))
    print('total', *(sum(c.values()) for c in counts))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input',type=Path,default=ROOT.parents[1]/'复核记录/十九边形/mixed/stage1.txt')
    parser.add_argument('--jobs',type=int,default=2)
    parser.add_argument('--cxx', default=os.environ.get('CXX','c++'))
    a = parser.parse_args()
    with TemporaryDirectory(prefix='p19-word-') as tmp:
        exe = [Path(tmp)/name for name in ('sweep','word')]
        out = [Path(tmp)/(p.name+'.txt') for p in exe]
        for p in exe:
            sp.run([a.cxx,'-std=c++17','-O3','-ffp-contract=off','-fsanitize=undefined',
                    '-fno-sanitize-recover=all',ROOT/(p.name+'.cpp'),'-o',p],check=True)
        def one(batch):
            key,rows = batch
            return key,[runs(p,key,rows) for p in exe]
        with ThreadPoolExecutor(a.jobs) as pool, out[0].open('x') as f, out[1].open('x') as g:
            for key,parts in pool.map(one,split(a.input)):
                for stream,part in zip((f,g),parts):
                    for s in sorted(part):
                        print(*key,-1,part[s],file=stream)
        compare([a.input,*out])

if __name__ == '__main__':
    main()
