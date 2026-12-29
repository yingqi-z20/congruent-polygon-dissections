"""Run all arithmetic-progression or real-offset bands for the regular 19-gon."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from math import gcd
from pathlib import Path
from time import monotonic
import os, subprocess as sp, sys, argparse, re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def bands(part):
    if part == 'ap':
        return [(h,s,b,j) for h in range(9,57,3) for b in range(1+(h%6==0))
                for s in range(1,(h+1)//2) if gcd(h,s)==1 for j in range(16)]
    if part == 'offset':
        return [(19,b,n,j,j+1) for b,n in [(0,128),(1,256)] for j in range(n)]
    raise ValueError(part)


def check(tag, directory):
    raw = directory/'raw'
    tasks = bands(tag)
    logs = []
    total = lines = 0
    for t in tasks:
        name = raw / ('-'.join(map(str,t))+'.txt')
        text = name.read_text()
        rows = text.splitlines()
        err = name.with_suffix('.err').read_text().splitlines()
        if tag == 'offset':
            _,b,m,j,_ = t
            rx = rf'n=19 beta={b} a={j}/{m} leaves=([1-9]\d*) made=\d+ unresolved=0 cpu [0-9.]+'
            match = re.fullmatch(rx, rows[0])
            if not match or len(rows) != 2 or not rows[1].startswith('dual '):
                raise RuntimeError(t, rows[:1])
            for line in err:
                if not re.fullmatch(r'leaves \d+ made \d+ unresolved 0 w \d+ at (?:-?\d+\.\d+ ){5}cpu \d+\.\d+', line):
                    raise RuntimeError(t, line)
            lines += 1
            total += int(match[1])
        elif len(rows)!=1 or err:
            raise RuntimeError(t,err[:2])
        logs.append(text)
    f=directory/(tag+'.txt')
    f.write_text(''.join(logs))
    if tag=='ap':
        report=sp.check_output([sys.executable,'-B',ROOT/'oddsmall/prime_ap_log.py',f,'19'],text=True)
    else:
        report=f'offset bands {lines} leaves {total} unresolved 0\n'
    print(report,end='')
    (directory/'summary.txt').write_text(report)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('part',choices=['ap','offset'])
    parser.add_argument('--jobs',type=int,default=1)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--cxx',default=os.environ.get('CXX','c++'))
    parser.add_argument('--fast',action='store_true')
    a=parser.parse_args()
    start=monotonic()
    raw=a.out/'raw'
    raw.mkdir(parents=True,exist_ok=False)
    exe=(a.out/'checker').resolve()
    opts=['-O3','-std=c++17','-ffp-contract=off','-Wall','-Wextra','-D_GLIBCXX_ASSERTIONS']
    if not a.fast:
        opts+=['-fsanitize=undefined','-fno-sanitize-recover=all']
    source=HERE/'ap19.cpp' if a.part=='ap' else HERE.parent/'offset/cover.cpp'
    sp.run([a.cxx,*opts,source,'-o',exe],check=True)
    queue=bands(a.part)
    if a.part=='offset':
        queue.sort(key=lambda t:(0 if t[1] and (t[3]>=196 or 74<=t[3]<126) else 1, t[3]%11,t[1]))
    else:
        queue.sort(key=lambda t: (t[0] not in (9,12,15,18,27), t[3]%5))
    def one(t):
        f=raw/('-'.join(map(str,t))+'.txt')
        with f.open('x') as out, f.with_suffix('.err').open('x') as err:
            res=sp.run([exe,*map(str,t)],stdout=out,stderr=err)
        if res.returncode:
            print('failed',t,res.returncode,flush=True)
            return t
    failed=[]
    with ThreadPoolExecutor(a.jobs) as pool:
        futs=[pool.submit(one,t) for t in queue]
        for i,p in enumerate(as_completed(futs),1):
            err=p.result()
            if err: failed.append(err)
            if i% (50 if a.part=='ap' else 4)==0 or i==len(queue):
                print(i,'/',len(queue),round(monotonic()-start,2),'s',flush=True)
    if failed:
        raise RuntimeError(failed)
    check(a.part,a.out)


if __name__=='__main__':
    main()
