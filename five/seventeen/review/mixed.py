"""Instrument the mixed sweep. Check every seed and stratified transitions.

Run each selected input alone. Compare its entire output against the children
found by exact containment, including when there should be no output.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from importlib.util import module_from_spec,spec_from_file_location
import re
from shutil import copyfile
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
from pathlib import Path
from cells import check,transitions,RECORDS

SRC = Path(__file__).resolve().parents[1]
BASE = SRC.parent/'thirteen/review'
sys.path.insert(0,str(BASE))
import observe
spec = spec_from_file_location('prior',BASE/'mixed.py')
prior = module_from_spec(spec)
spec.loader.exec_module(prior)


def build(tmp,cxx,final=False,restart=False):
    for src in [*SRC.glob('*.hpp'),SRC/'sweep.cpp']:
        copyfile(src,tmp/src.name)
    observe.angles(tmp)
    path = tmp/'angles_audit.hpp'
    path.write_text(re.sub(r'\b13\b','17',path.read_text()))
    observe.poly(tmp)
    observe.paired(tmp,tmp)
    if restart:
        copyfile(SRC/'review/restart.hpp',tmp/'restart.hpp')
        observe.edit(tmp/'orbit.hpp',
                     ('return Paired::observed(*this,radius,s.X,false,banned);',
                      'Paired::geometric=true;'
                      'bool result=Paired::observed(*this,radius,s.X,false,banned);'
                      'Paired::geometric=false;return result;'))
        observe.edit(tmp/'paired.hpp',
                     ('struct Task {','#include "restart.hpp"\nstruct Task {'),
                     ('++stats.restarts;slow=true;sat=solve();',
                      '++stats.restarts;check(boards.size()==1&&selected.empty());'
                      'sat=Restart(boards[0]).possible();'))
    exe = tmp/'check'
    if final:
        for src in ('mirror.cpp','line.cpp','reduced.cpp'):
            copyfile(SRC/src,tmp/src)
    source = tmp/('mirror.cpp' if final else 'sweep.cpp')
    sp.run([cxx,'-O3','-ffp-contract=off','-std=c++17',source,'-o',exe],check=True)
    return exe


def select(level,forms,parents,kept):
    if level==0:
        return [((j,d,-1),None) for j,d in sorted(forms)]
    # One per J, one per dimension, one per outcome (retained or
    # excluded), also at least one of each parity of J if present.
    examples = {}
    for p in parents:
        j,d,k = p.key
        for i in range(forms[j,d]) if level==2 else (k,):
            key = j,d,i
            task = key,p
            found = task in kept
            for label in [('j',j),('dim',p.dim,found),('parity',j%2,found)]:
                examples.setdefault(label,task)
    return list(dict.fromkeys(examples.values()))


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs',type=int,default=2)
    parser.add_argument('--cxx',default='c++')
    parser.add_argument('--inputs',type=Path,help='save selected parent records')
    parser.add_argument('--restart',action='store_true',help='rebuild each large mask at every decision')
    parser.add_argument('--level',type=int,choices=range(8))
    args = parser.parse_args()
    data = []
    with TemporaryDirectory() as folder, ThreadPoolExecutor(args.jobs) as pool:
        exe = build(Path(folder),args.cxx,restart=args.restart)
        proc = sp.run([exe,'forms'],capture_output=True,text=True,check=True)
        prior.statistics(proc.stderr)
        check(proc.stdout==(RECORDS/'mixed/forms.txt').read_text(),'contact sets')
        forms = Counter(tuple(map(int,line.split()[:2])) for line in proc.stdout.splitlines())
        check(len(forms)==56 and sum(forms.values())==992,'groups')
        print('level tasks retained points segments polygons domains probes clips drops failed folded empty ranges')
        for level,parents,children,kept in transitions(False):
            if args.level is not None and level!=args.level:
                continue
            scale,r,edge,cap,steps,gap = prior.SCHEDULE[level]
            tasks = select(level,forms,parents,kept)

            def one(task):
                (j,d,i),p = task
                cmd = [exe,*map(str,(j,d,scale,r,edge,cap,steps,i,0,gap))]
                if p:
                    cmd.append('resume')
                request = p.line.split(' ',3)[-1]+'\n' if p else ''
                proc = sp.run(cmd,input=request,capture_output=True,text=True)
                if proc.returncode not in (0,1):
                    raise ValueError(task,request,proc.stderr[-800:])
                stats = prior.statistics(proc.stderr)
                *lines,report = proc.stdout.splitlines()
                n = 1 if i>=0 else forms[j,d]
                counts = re.fullmatch(rf'scan {j} {d} idx {i} forms {n} jobs 1 domains (\d+) trials \d+ '
                                      rf'nodes \d+ probes (\d+) over \d+ open {len(lines)} cpu [0-9.e+-]+',report)
                check(counts and proc.returncode==int(bool(lines)),report)
                check(Counter(lines)==Counter(kept.get(task,[])),level,task,request,'children')
                stats['domains'],stats['probes'] = map(int,counts.groups())
                stats['rows'] = len(lines)
                for line in lines:
                    stats['dim'+line.split()[1]] = stats.get('dim'+line.split()[1],0)+1
                return Counter(stats)

            total = sum(pool.map(one,tasks),Counter())
            for (j,d,i),p in tasks:
                data.append(f'{level} {j} {d} {i} '+(p.line.split(' ',3)[-1] if p else 'seed'))
            if not level:
                check(total['rows']==len(children),'seed')
            print(level,len(tasks),*(total[k] for k in ('rows','dim0','dim1','dim2','domains','probes',
                  'AngleAudit.clips','AngleAudit.drops','Paired.failed','Paired.folded',
                  'Farkas.empty','Farkas.ranges')),flush=True)
    if args.inputs:
        args.inputs.write_text('\n'.join(data)+'\n')
    print('checked seed and selected transitions' if args.level is None else f'checked level {args.level}')


if __name__=='__main__':
    run()
