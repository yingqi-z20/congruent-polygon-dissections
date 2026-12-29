"""Map whole cells to the SMT domains or recheck them with observers.

Uses fractions and relative interiors. No calls to the original Python
classifiers. Run local_smt.py separately for the universal implications.
"""
import argparse
from collections import Counter,defaultdict
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from pathlib import Path
import re
import subprocess as sp
from tempfile import TemporaryDirectory

from cells import Cell,check,F,RECORDS
from mixed import build,prior


def classify(c):
    j,d,_ = c.key
    p = [(Q(x,z),Q(y,z)) for x,y,z in c.v]
    ts = [(Q(l,F),Q(r,F)) for l,r in c.t]
    if d!=7 or j>1:
        return None
    if j==0 and c.g<=6*F and all(1<a<Q(21,20) and Q(17,2)<=b<Q(341,40) for a,b in p):
        if all(Q(7,20)<=l<=r<=Q(51,100) for l,r in ts):
            return 'rectangle'
    if j==0 and all(1<=a<Q(503,500) and b==7*a for a,b in p):
        if all(any(Q(1,10)<=u<v<=Q(53,100) for u,v in ((l,r),(17-r,17-l))) for l,r in ts):
            return 'line'
    if c.g>4*F:
        return None

    def close(A,B,labels,fine=False):
        radius = Q(1,1024 if fine else 128)
        width = Q(1,256 if fine else 128)
        if any(max(abs(a-A),abs(b-B))>radius for a,b in p):
            return False
        return all(any(abs((l+r)/2-Q(k,2)-17*m)+(r-l)/2<=width
                       for k in labels for m in (-1,0,1)) for l,r in ts)

    diff = [7*a-b-17 for a,b in p]
    line = min(diff)==max(diff)==0
    side = not line and min(diff)*max(diff)>=0
    if j==0:
        if close(3,4,[29]) and all(a>=3 and b>=4 for a,b in p):
            if side:
                return 'ratio'
            if line and c.g<=3*F and close(3,4,[29],True):
                return 'pair'
        if close(2,6,[31,33]) and all(a<=2 and b<=6 for a,b in p):
            return 'ratio'
        if c.g<=3*F and close(3,5,[31],True):
            return 'pair'
    if j==1 and (close(3,5,[30,32]) or close(2,6,[32,0])):
        return 'ratio'
    if close(4,8,[3] if j==0 else [2,4],True):
        return 'chain'
    return None


def inputs(path):
    totals=defaultdict(Counter)
    rest=defaultdict(list)
    for line in path.read_text().splitlines():
        c=Cell(line)
        tag=classify(c)
        if tag is None:
            rest[c.key].append(line.split(' ',3)[-1])
        totals[tag or 'geometric'].update(rows=1,bands=len(c.t))
    for k,t in sorted(totals.items()):
        print(path.stem,k,t['rows'],t['bands'],flush=True)
    return rest


def run():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs',type=int,default=3)
    parser.add_argument('--cxx',default='c++')
    parser.add_argument('--mapping-only',action='store_true')
    parser.add_argument('--restart',action='store_true',help='rebuild each large mask at every decision')
    args=parser.parse_args()
    check(not inputs(RECORDS/'grid/stage9.txt'),'control grid')
    rest=inputs(RECORDS/'mixed/stage7.txt')
    check(sum(map(len,rest.values()))==2298,'stage 7')
    if args.mapping_only:
        return
    # Use the stronger common radius 5 on all remaining inputs. This is
    # independent of the original assignment of radius 4 to the cycles.
    with TemporaryDirectory() as folder, ThreadPoolExecutor(args.jobs) as pool:
        exe=build(Path(folder),args.cxx,True,args.restart)
        print('scale rows domains probes failed folded empty ranges kept',flush=True)
        for scale,r,edge,cap,budget,gap in [(1024,5,4,200,700,10),(2048,7,8,240,850,16),(4096,8,16,480,1100,18)]:
            def work(item):
                (j,d,i),rows=item
                p=sp.run([exe,*map(str,(j,d,scale,r,edge,cap,budget,i,0,gap)),'resume'],
                         input=''.join(row+'\n' for row in rows),text=True,capture_output=True)
                check(p.returncode in (0,1),j,d,i,p.stderr[-1000:])
                *kept,record=p.stdout.splitlines()
                m=re.fullmatch(rf'scan {j} {d} idx {i} forms 1 jobs {len(rows)} domains (\d+) trials \d+ '
                               rf'nodes \d+ probes (\d+) over \d+ open {len(kept)} cpu [0-9.e+-]+',record)
                check(m and p.returncode==int(bool(kept)),record)
                stats=Counter(prior.statistics(p.stderr))
                stats.update(rows=len(rows),domains=int(m[1]),probes=int(m[2]),kept=len(kept))
                return (j,d,i),kept,stats

            tasks=[(key,rows[i:i+25]) for key,rows in sorted(rest.items()) for i in range(0,len(rows),25)]
            totals=Counter()
            rest=defaultdict(list)
            for key,kept,stats in pool.map(work,tasks):
                if kept:
                    rest[key].extend(kept)
                totals.update(stats)
            print(scale,*(totals[x] for x in ['rows','domains','probes','Paired.failed','Paired.folded',
                  'Farkas.empty','Farkas.ranges','kept']),flush=True)
            if scale==1024:
                tail=(RECORDS/'mixed/tail7.txt').read_text().splitlines()
                expected=Counter(tail[i-1] for i in (49,50,51,52,55,56))
                actual=Counter(' '.join(map(str,key))+' '+line for key,rows in rest.items() for line in rows)
                check(actual==expected,'residuals differ from archived six')
            if not rest:
                break
        check(not rest,'remaining',len(rest))
    print('remaining 0')


if __name__=='__main__':
    run()
