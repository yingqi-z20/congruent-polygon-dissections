"""Replay all (h, step, beta, band) from fresh boxes. Repartition three large bands.

Only the choice of when to try the vertex test changes. The checkers are
those of the proof. No original log is used to decide whether a box passes.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from math import gcd
from pathlib import Path
import re
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

SRC = Path(__file__).resolve().parents[1]
EXTRA = {(27,4,0,0), (30,7,1,0), (42,5,1,0)}


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out', type=Path)
    parser.add_argument('--jobs', type=int, default=4)
    parser.add_argument('--cxx', default='c++')
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=False)
    tasks = [(h,s,b,k) for h in range(9,51) if h%3 == 0
             for s in range(1,h) if s*2 < h and gcd(h,s)==1
             for b in (0,1) if b==0 or h%2==0 for k in range(16)]
    if len(tasks) != 1952 or not EXTRA.issubset(tasks):
        raise ValueError('bands')
    with TemporaryDirectory() as tmp:
        path = Path(tmp)
        code = (SRC/'ap17.cpp').read_text()
        if code.count('if(h>18)') != 1:
            raise ValueError('unexpected source')
        (path/'extra.cpp').write_text(code.replace('if(h>18)', 'if(h>48)'))
        flags = ['-std=c++17','-O3','-ffp-contract=off','-Wall','-Wextra','-I',SRC]
        sp.run([args.cxx,*flags,SRC/'ap17.cpp','-o',path/'ordinary'],check=True)
        sp.run([args.cxx,*flags,'-fsanitize=undefined','-fno-sanitize-recover=all',
                path/'extra.cpp','-o',path/'extra'],check=True)
        def work(key):
            exe = path/('extra' if key in EXTRA else 'ordinary')
            result = sp.run([exe,*map(str,key)],check=True,text=True,capture_output=True)
            h,s,b,k = key
            if result.stderr or not re.fullmatch(
                rf'n=17 h={h} step={s} beta={b} v={k}/16 boxes=[1-9]\d* certificates=[1-9]\d*(?: \d+:\d+/\d+)+\n',
                result.stdout):
                raise ValueError(key,result)
            return result.stdout
        rows = {}
        with ThreadPoolExecutor(args.jobs) as pool:
            items = {pool.submit(work,k):k for k in sorted(tasks,key=lambda k:(k not in EXTRA,k))}
            for done in as_completed(items):
                rows[items[done]] = done.result()
                if len(rows)%100 == 0:
                    print(len(rows), '/', len(tasks), flush=True)
    target = args.out/'ap.txt'
    target.write_text(''.join(rows[k] for k in tasks))
    audit = SRC.parents[1]/'oddsmall/prime_ap_log.py'
    summary = sp.check_output([sys.executable,'-B',audit,target,'17'],text=True)
    (args.out/'summary.txt').write_text(summary)
    print(summary,end='')


if __name__ == '__main__':
    run()
