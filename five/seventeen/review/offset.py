"""Rebuild selected offset trees, then verify every leaf independently."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'review'))
from offset_trace import instrument, HEADER

CASES = [(0,x) for x in (0,1,3,8,12,16,32,36,38,40,42,43,44,49,51,55)] + [
         (1,x) for x in (0,7,13,27,72,76,78,80,84,85,86,87,91,96,101,105)]


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs',type=int,default=2)
    parser.add_argument('--cxx',default='c++')
    parser.add_argument('--all', action='store_true')
    args = parser.parse_args()
    cases = [(b,k) for b in range(2) for k in range(64<<b)] if args.all else CASES
    log = HERE.parents[2]/'复核记录/十七边形/offset/offset.txt'
    archive = log.read_text().splitlines()
    with TemporaryDirectory() as folder:
        work = Path(folder)
        instrument(work)
        options = [args.cxx,'-std=c++17','-O3','-ffp-contract=off']
        sp.run([*options,work/'cover.cpp','-o',work/'export'],check=True)
        sp.run([*options,'-fsanitize=undefined','-fno-sanitize-recover=all',
                HERE/'offset.cpp','-o',work/'verify'],check=True)

        def check(key):
            b,k = key
            with TemporaryDirectory(dir=work) as tmp:
                summary = sp.check_output([work/'export','17',str(b),str(64<<b),str(k),str(k+1)],
                                          cwd=tmp,text=True).splitlines()
                with (Path(tmp)/'tree.txt').open('rb') as source:
                    report = sp.check_output([work/'verify'],stdin=source,text=True)
            row = tuple(map(int,report.split()))
            wanted = f'n=17 beta={b} a={k}/{64<<b} leaves={row[2]} made={sum(row[8:11])} unresolved=0'
            if not (len(row)==len(HEADER.split()) and row[:2]==key and row[2]==sum(row[3:7])
                    and len(summary)==2 and summary[0].split(' cpu ')[0]==wanted
                    and summary[1].split()[:2]==['dual',str(row[5]+row[6])]):
                raise ValueError(key,summary,report)
            pos = 2*(64*b+k)
            if (archive[pos].split(' cpu ')[0]!=wanted
                    or archive[pos+1].split()!=summary[1].split()):
                raise ValueError(key,'archive mismatch',summary,archive[pos:pos+2])
            return row
        print(HEADER,flush=True)
        with ThreadPoolExecutor(args.jobs) as pool:
            total=0
            for row in pool.map(check,cases):
                print(*row,flush=True)
                total+=row[2]
        print('verified',len(cases),'bands',total,'leaves')


if __name__=='__main__':
    run()
