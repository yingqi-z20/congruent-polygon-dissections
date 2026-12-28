"""Reconstruct the ten positive-center cases, then finish all their open records."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
import re
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
from time import monotonic

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent))
from replay11 import build, check, parallel, run

mixed = here.parent / 'mixed'
sizes = {'04':588, '13':960}
pairs = ['13','04','22','14','23','24','31','32','33','34']
# Only the order of necessary tests depends on profiling. Every input row
# must finish with zero residual domains. No known-good flags are accepted.
prefilter = {
    180,182,233,255,257,262,263,280,282,283,284,285,286,291,292,298,300,
    301,302,303,307,308,309,310,311,312,313,330,332,333,335,336,337,338,
    339,340,368,402,407,411,412,413,415,416,418,421,542,543,544,552,561,
    562,563
}
flags = {'04':[(128,3,8,88,200)], '13':[(64,3,8,50,128),(128,4,8,130,300)]}
fields = 'domains tiny shifts near trials nodes probes over'.split()


def archived(k):
    data = (mixed/'logs'/(k+'.txt')).read_text().splitlines()
    check(len(data)==sizes[k]+1 and all(x.startswith('open ') for x in data[:-1]), k)
    check(re.fullmatch(rf'm={k[0]} d={k[1]} .* open {sizes[k]} depth \d+ cpu [0-9.]+',
                       data[-1]), data[-1])
    return data[:-1]


def initial(binpath, out, pair):
    m,d = pair
    limit = {'04':16,'13':64}.get(pair,256)
    cmd = [binpath/'base',m,d,str(limit),'5','6']
    with (out/(pair+'.err')).open('x') as log:
        res = sp.run(cmd, stdout=sp.PIPE, stderr=log, text=True)
    data = res.stdout.splitlines()
    count = sizes.get(pair,0)
    check(res.returncode==int(count>0) and len(data)==count+1, (pair,res.returncode))
    check(re.fullmatch(rf'm={m} d={d} blocks \d+ trials \d+ lc \d+ dfs \d+ open {count}'
                       r' depth \d+ cpu [0-9.]+', data[-1]), data[-1])
    if count:
        check(data[:-1]==archived(pair), ('archive differs',pair))
    (out/(pair+'.txt')).write_text(res.stdout)
    print(pair, data[-1], flush=True)


def stage(cmd, data, kind, tag):
    check(bool(data), 'empty stage')
    res = sp.run(list(map(str,cmd)), input='\n'.join(data)+'\n',
                 stdout=sp.PIPE, stderr=sp.PIPE, text=True)
    lines = res.stdout.splitlines()
    check(res.returncode in (0,1) and lines, (tag,cmd,res.stderr[-1000:]))
    tail = lines.pop()
    n = len(lines)
    check(res.returncode==int(n>0), (tag,cmd,tail))
    if kind=='resume':
        pat = rf'subset m=0 d=4 jobs {len(data)} blocks \d+ trials \d+'
        prefix = 'open '
    else:
        pat = rf'scan m {tag[0]} jobs {len(data)}' + ''.join(rf' {k} (\d+)' for k in fields)
        prefix = 'edge '
    match = re.fullmatch(pat+rf' open {n} cpu [0-9.]+', tail)
    check(match and all(row.startswith(prefix) for row in lines),(tag,cmd,tail))
    result = Counter(dict(zip(fields,map(int,match.groups()))))
    return lines,result


def finish(binpath, item):
    pair,i,line = item
    tag = f'{pair}-{i:04}'
    data = [line]
    counts = Counter()
    pre = pair=='04' and i in prefilter
    if pre:
        data, _ = stage([binpath/'resume',0,4,64,7,9], data, 'resume', tag)
    n = len(data)
    history = []
    for options in flags[pair]:
        if not data:
            break
        data, info = stage([binpath/'scan',pair[0],*options], data, 'scan', tag)
        counts += info
        history.append(len(data))
    check(not data,(tag, 'unresolved',data[:3]))
    digest = hashlib.sha256((line+'\n').encode()).hexdigest()
    return [pair,i,digest,int(pre),n,history[0] if history else 0,
            *[counts[k] for k in fields],len(data)]


def tail(binpath, out, jobs):
    run([sys.executable,'-I','-S','-B',here/'check_near.py'],here,out/'near.txt')
    status = (out/'near.txt').read_text().splitlines()
    check(len(status)==12 and status[-1].startswith('checked 11 neighborhoods faces=132 '),
          'integer certificate')
    run([binpath/'integer'],here,out/'integer.txt')
    near = (out/'integer.txt').read_text().splitlines()
    check(len(near)==12 and near[-1]=='near 11 open 0' and
          all(row.endswith(' ok') for row in near[:-1]), near)
    items = [(p,i,line) for p in sizes for i,line in enumerate(archived(p),1)]
    check(len(items)==1548 and prefilter<=set(range(1,589)), 'domain count')
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        work = [pool.submit(finish,binpath,it) for it in items]
        results = []
        for idx, f in enumerate(work,1):
            results.append(f.result())
            if idx%150==0 or idx in (588,1548):
                print('tail',idx,'of',len(items),flush=True)
    header = 'pair row sha256 resume scan_input retry'.split()+fields+['open']
    with (out/'trace.tsv').open('x') as f:
        for row in [header,*results]:
            print(*row,sep='\t',file=f)
    summary = [near[-1]]
    for pair in sizes:
        rows = [t for t in results if t[0]==pair]
        check(len(rows)==sizes[pair] and not any(t[-1] for t in rows),pair)
        totals = [sum(t[j] for t in rows) for j in range(3,len(header))]
        summary.append(pair+' rows '+str(len(rows))+' '+
                       ' '.join(f'{k} {v}' for k,v in zip(header[3:],totals)))
    (out/'summary.txt').write_text('\n'.join(summary)+'\n')
    print(*summary, sep='\n', flush=True)


def main():
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True,help='new log directory')
    p.add_argument('--jobs',type=int,default=1)
    checks = p.add_mutually_exclusive_group()
    checks.add_argument('--fast',action='store_true',help='omit UBSan')
    checks.add_argument('--asan',action='store_true',help='add AddressSanitizer')
    p.add_argument('--only-tail',action='store_true',help='assume the archived two inputs')
    p.add_argument('--cxx',default=os.environ.get('CXX','c++'))
    a = p.parse_args()
    check(a.jobs>0,'jobs')
    out = a.out.resolve()
    out.mkdir(parents=True,exist_ok=False)
    start = monotonic()
    sources = {'resume':mixed/'resume.cpp','integer':here/'integer.cpp','scan':here/'scan.cpp'}
    if not a.only_tail:
        sources['base'] = mixed/'verify.cpp'
        run([sys.executable,'-B',mixed/'triple.py'],mixed,out/'triple.txt')
    with TemporaryDirectory(prefix='n11-positive-') as temp:
        binpath = Path(temp)
        parallel(list(sources),lambda k:build(sources[k],binpath/k,a),min(a.jobs,4))
        if not a.only_tail:
            parallel(pairs,lambda k:initial(binpath,out,k),a.jobs)
        tail(binpath,out,a.jobs)
    print('success', 'tail only' if a.only_tail else 'all ten groups',
          round(monotonic()-start,1),'s',flush=True)


if __name__=='__main__':
    main()
