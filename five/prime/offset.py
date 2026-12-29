"""All orientation bands of the sixfold real offset test."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import os
from pathlib import Path
import re
import subprocess as sp
from time import monotonic

SRC = Path(__file__).resolve().parents[1]/'offset'/'cover.cpp'


def check(t, text, errors):
    n,b,m,j = t
    rows = text.splitlines()
    rx = rf'n={n} beta={b} a={j}/{m} leaves=([1-9]\d*) made=(\d+) unresolved=0 cpu [0-9.]+'
    match = re.fullmatch(rx, rows[0]) if rows else None
    if (len(rows) != 2 or not match or
            not re.fullmatch(r'dual \d+(?: \d+:\d+/\d+)*\s*',rows[1])):
        raise RuntimeError(t, rows[:1])
    for line in errors.splitlines():
        if not re.fullmatch(r'leaves \d+ made \d+ unresolved 0 w \d+ at (?:-?\d+\.\d+ ){5}cpu \d+\.\d+',line):
            raise RuntimeError(t, line)
    leaves, made = map(int,match.groups())
    parts = sum(map(int,re.findall(r':(\d+)/',rows[1])))
    if parts > made or (b and parts != made):
        raise ValueError(t, parts, made)
    return leaves, made


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('sides',type=int)
    p.add_argument('--parts',type=int,default=256,help='twice as many bands for beta=1')
    p.add_argument('--jobs',type=int,default=1)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--cxx',default=os.environ.get('CXX','c++'))
    p.add_argument('--fast',action='store_true')
    p.add_argument('--retry',action='store_true',help='reuse individually verified outputs')
    a=p.parse_args()
    if not (5 <= a.sides <= 40 and 1 <= a.parts <= 2**20 and not (a.parts & (a.parts-1))):
        raise ValueError(a)
    start=monotonic()
    raw=a.out/'raw'
    raw.mkdir(exist_ok=a.retry,parents=True)
    exe=(a.out/'checker').resolve()
    opts=['-O3','-std=c++17','-ffp-contract=off','-Wall','-Wextra','-D_GLIBCXX_ASSERTIONS']
    if not a.fast:
        opts+=['-fsanitize=undefined','-fno-sanitize-recover=all']
    sp.run([a.cxx,*opts,SRC,'-o',exe],check=True)
    tasks=[(a.sides,b,m,j) for b,m in enumerate((a.parts,a.parts*2)) for j in range(m)]
    def priority(t):
        n,b,m,j=t
        x=(2*j+1)/(2*m)
        return (min(abs(x-u) for u in (2/3+1/(3*n), 2/3-1/(3*n), 1-2/n, 1/4)) > .02,
                not b,j%47,j)
    def one(t):
        f=raw/('-'.join(map(str,t))+'.txt')
        err=f.with_suffix('.err')
        if a.retry and f.exists() and err.exists():
            try:
                return *check(t,f.read_text(),err.read_text()),f.read_text()
            except (RuntimeError,ValueError):
                pass
        with f.open('w') as out,err.open('w') as errors:
            res=sp.run([exe,*map(str,t),str(t[-1]+1)],stdout=out,stderr=errors)
        if res.returncode:
            print('failed',t,res.returncode,flush=True)
            return None
        return *check(t,f.read_text(),err.read_text()),f.read_text()
    results={}
    with ThreadPoolExecutor(a.jobs) as pool:
        futs={pool.submit(one,t):t for t in sorted(tasks,key=priority)}
        for i,fut in enumerate(as_completed(futs),1):
            results[futs[fut]]=fut.result()
            if i%8==0 or i==len(tasks):
                print(i,'/',len(tasks),round(monotonic()-start,2),'s',flush=True)
    failed=[t for t in tasks if not results[t]]
    if failed:
        raise RuntimeError(failed)
    (a.out/'offset.txt').write_text(''.join(results[t][2] for t in tasks))
    for b in (0,1):
        q=[results[t] for t in tasks if t[1]==b]
        print('beta',b,'bands',len(q),'leaves',sum(r[0] for r in q),
              'made',sum(r[1] for r in q),'unresolved 0')


if __name__=='__main__':
    main()
