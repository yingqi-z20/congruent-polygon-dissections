"""Generate the larger static tables and run independent AP bands."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from time import monotonic
from math import gcd
import argparse
import os
import subprocess as sp
import sys
HERE = Path(__file__).resolve().parent
BASE = HERE.parents[2] / 'oddsmall'

def header():
    x = (BASE / 'verify_prime_ap.cpp').read_text().split('\nint main(int argc')[0]
    # 9-bit steps, nominal depth 8. Changing the path base must include
    # the partial path and last edge checks in the two vertex routines.
    x = x.replace('using K=uint64_t;', 'using K=__uint128_t;')
    x = x.replace('mask[128]', 'mask[192]').replace('h<=60', 'h<=90')
    x = x.replace('[64]', '[96]').replace('req+64', 'req+96')
    x = x.replace('256', '512').replace('size()>512','size()>256')
    if x.count('512')!=16:
        raise ValueError(x.count('512'))
    return x+'\n'

def tests(p):
    return [(h,s,b,j) for h in range(9,3*p,3) for s in range(1,(h+1)//2) if gcd(s,h)==1
            for b in range(1+(h%6==0)) for j in range(16)]

def main():
    arg=argparse.ArgumentParser()
    arg.add_argument('sides',type=int,choices=[11,13,17,19,23,29,31])
    arg.add_argument('--jobs',type=int,default=1)
    arg.add_argument('--out',type=Path,required=True)
    arg.add_argument('--cxx',default=os.environ.get('CXX','c++'))
    arg.add_argument('--fast',action='store_true')
    arg.add_argument('--build',action='store_true')
    arg.add_argument('--continue-run',action='store_true')
    arg.add_argument('--step',type=int)
    arg.add_argument('--limit',type=int)
    arg.add_argument('--start',type=int,default=9)
    a=arg.parse_args()
    start=monotonic()
    p=a.sides
    raw=a.out/'raw'
    raw.mkdir(parents=True,exist_ok=a.continue_run)
    (a.out/'common.hpp').write_text(header())
    exe=(a.out/'checker').resolve()
    opts=['-O3','-std=c++17','-ffp-contract=off','-Wall','-Wextra','-D_GLIBCXX_ASSERTIONS',
          f'-DAP_SIDES={p}', '-I', a.out.resolve()]
    if not a.fast:
        opts+=['-fsanitize=undefined','-fno-sanitize-recover=all']
    sp.run([a.cxx,*opts,HERE/'prog.cpp','-o',exe],check=True)
    if a.build:
        return
    def fname(t):
        return raw/('-'.join(map(str,t))+'.txt')
    def work(t):
        f=fname(t)
        if a.continue_run and f.exists() and f.read_text().strip() and not f.with_suffix('.err').stat().st_size:
            return True
        with f.open('w') as out,f.with_suffix('.err').open('w') as err:
            r=sp.run([exe,*map(str,t)],stdout=out,stderr=err)
        return not r.returncode and f.stat().st_size and not f.with_suffix('.err').stat().st_size
    tasks=tests(p)
    queue=[t for t in tasks if (not a.step or t[1]==a.step)
            and (not a.limit or t[0]<=a.limit) and t[0]>=a.start]
    queue.sort(key=lambda t:(0 if t[1]==1 and t[0]<=p and t[3] in (1,2,12,13,14) else 1,
                             t[0]>p,t[0] not in (9,12,15,18,21), t[3]%5))
    failed=[]
    print('total',len(queue),flush=True)
    with ThreadPoolExecutor(a.jobs) as pool:
        futures={pool.submit(work,t):t for t in queue}
        for i,f in enumerate(as_completed(futures),1):
            if not f.result():
                t=futures[f]
                print('failed',t,fname(t).with_suffix('.err').read_text()[-220:],flush=True)
                failed.append(t)
            if i%50==0 or i==len(futures):
                print(i,'/',len(queue),round(monotonic()-start,2),'s',flush=True)
    if failed:
        raise RuntimeError(failed)
    if all(fname(t).exists() and fname(t).stat().st_size and
           not fname(t).with_suffix('.err').stat().st_size for t in tasks):
        f=a.out/'ap.txt'
        f.write_text(''.join(fname(t).read_text() for t in tasks))
        s=sp.check_output([sys.executable,'-B',BASE/'prime_ap_log.py',f,str(p)],text=True)
        print(s,end='')
        (a.out/'summary.txt').write_text(s)

if __name__=='__main__':
    main()
