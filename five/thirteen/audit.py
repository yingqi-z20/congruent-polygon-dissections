"""Check the stored evidence for Theorem 41, using only the standard library.

This verifies record coverage and agreement. It does not redo the geometry,
the model reduction, the original searches or the independent tree checks.
"""
from collections import Counter
from csv import DictReader
from hashlib import sha256
from itertools import product
from math import gcd
from pathlib import Path
import re
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DATA = ROOT / '复核记录' / '十三边形'


def check(ok, *msg):
    if not ok:
        raise ValueError(*msg)


def rows(f):
    return f.read_text(encoding='utf-8').splitlines()


def algebra():
    t = DATA/'python'
    cases = runpy.run_path(str(HERE.parent/'replay13.py'))['PY_TESTS']
    check(rows(t/'summary.txt') == [n+' ok' for n in cases] and len(cases) == 9, 'algebra')
    for n in cases:
        p = t/Path(n).name
        check(p.with_suffix('.txt').stat().st_size and not p.with_suffix('.err').stat().st_size, n)
    for n in ('certificate', 'reflection_certificate'):
        a = rows(t/(n+'.txt'))
        check(len(a) == 8 and all(s.startswith(f'{i} ') and s.endswith(' []') for i,s in enumerate(a)), n)
    a = rows(t/'verify_direct13.txt')
    check(len(a)==5 and all(s.startswith(f'row {i} ') and s.endswith(' surviving 0')
                            for i,s in enumerate(a,1)), a)
    check(rows(t/'check_identities.txt') == ['identities verified'], 'identities')
    t = DATA/'extra'
    for p,name in ((67783,'rank'),(39937,'rank-secondary')):
        a = rows(t/(name+'.log'))
        check(a[0].startswith(f'prime {p} primitive root of order 78 '), a[0])
        check(a[-1]=='verified 630 cubic systems {54: 280, 55: 280, 56: 70}', a[-1])
    check(rows(t/'characters.log')[-1]=='both exceptional lists covered', 'characters')
    check(rows(t/'compare.txt')[-1]=='verified 45123 nodes, 271875 vertex occurrences','vertex compare')
    a = rows(t/'planar.txt')
    check(len(a)==6 and all(s.endswith(' residual 0') for s in a), 'planar')
    a = rows(t/'rotation.txt')[-1]
    check(a.startswith('rotation groups=24 intervals= 1458 ') and a.endswith(' residual=0'),a)
    ctr=Counter()
    for line in rows(HERE.parent/'cover.tsv'):
        n,i,j,l,r,*_ = map(int,line.split())
        if n==13:
            check(l == ctr[i,j]-2**32 and l<r<=2**32, 'rotation coverage',line)
            ctr[i,j]+=r-l
    check(ctr=={k:2**33 for k in product(range(1,13),(0,2))}, 'rotation endpoints')
    print('Algebra 9 programs, two rank tables of 630 systems, 1458 intervals, 271875 vertex records')


def tree_names(path, names):
    seen=set()
    for line in rows(path/'trees.sha256'):
        m = re.fullmatch(r'([0-9a-f]{64})  ([a-z0-9.-]+)',line)
        check(m and m[2] not in seen, line)
        seen.add(m[2])
    check(seen==names, path, 'tree stream list')


def table(part, key, expected):
    t = DATA/'trees'/part
    table = {}
    with (t/'bands.tsv').open(encoding='ascii') as f:
        for record in DictReader(f,delimiter='\t'):
            r = {k:int(v) for k,v in record.items()}
            name = tuple(r[k] for k in key)
            check(name not in table and min(r.values())>=0 and r['leaves']>0,part,name)
            table[name]=r
    check(set(table)==expected,part,'coverage')
    first=next(iter(table.values()))
    total={'bands':len(table)}
    for k in first:
        if k not in key:
            total[k]=(max if k in ('depth','path') else sum)(r[k] for r in table.values())
    check(rows(t/'summary.txt') == [f'{k} {v}' for k,v in total.items()],part,'totals')
    tree_names(t,{part+'-'+'-'.join(map(str,k))+'.txt' for k in expected})
    return table, total


def boxes():
    fixed=DATA/'fixed'
    h3=DATA/'trees'/'h3'
    tree_names(h3,{'h3.txt'})
    raw=rows(fixed/'h3.txt')
    h=rows(h3/'summary.txt')
    check(len(raw)==32 and len(h)==19,'h3')
    counts=Counter()
    for i in range(16):
        m=re.fullmatch(rf'band {i} leaves (\d+) centroid (\d+) lists (\d+) used (\d+)',h[i])
        check(m and re.fullmatch(rf'n=13 v={i}/16 boxes {m[1]} +certificates {m[3]} +cpu [0-9.]+',
                                 raw[2*i].strip()),'h3',i)
        counts.update(dict(enumerate(map(int,m.groups()))))
    check([counts[i] for i in range(4)]==[2252087,394,15657,15556] and
          h[16].startswith('bands 16 leaves 2252087 centroid 394 by list 2251693 '), h[16])
    tab, tot=table('offset',('beta','band'),set(product(range(2),range(64))))
    offset=[0,0]
    for b in range(2):
        orig=rows(fixed/f'offset{b}.txt')
        check(len(orig)==128,'offset',b)
        for j in range(64):
            r=tab[b,j]
            made=r['centers']+r['gates']+r['trees']
            dual=r['refined']+r['paired']
            check(r['leaves']==r['single']+r['shape']+dual,'offset partition',b,j)
            check(orig[2*j].startswith(f"n=13 beta={b} a={j}/64 leaves={r['leaves']} made={made} unresolved=0 cpu ")
                  and orig[2*j+1].startswith(f'dual {dual} '),'offset search',b,j)
            offset[b]+=r['leaves']
    check(offset==[20609308,128922141] and tot['leaves']==sum(offset),'offset counts')
    check(rows(fixed/'summary.txt')==rows(fixed/'raw/rot.txt')+[
        'h3 bands 16 leaves 2252087 open 0','offset0 bands 64 leaves 20609308 open 0',
        'offset1 bands 64 leaves 128922141 open 0'],'fixed totals')
    check(rows(fixed/'raw/rot.txt')==['covered 212 patterns 18576 intervals 235527686 nodes'],'rot')
    cases={(h,s,b,j) for h in range(9,39,3) for s in range(1,(h+1)//2) if gcd(h,s)==1
           for b in (0,1) if not b or h%6==0 for j in range(16)}
    tab,tot=table('ap',('h','step','beta','band'),cases)
    logs=HERE/'logs'
    check(subprocess.check_output([sys.executable,'-I','-S','-B',ROOT/'oddsmall'/'prime_ap_log.py',
                                   logs/'ap.txt','13'])==(logs/'ap_count.txt').read_bytes(),'AP log')
    for line in rows(logs/'ap.txt'):
        m=re.match(r'n=13 h=(\d+) step=(\d+) beta=(\d+) v=(\d+)/16 boxes=(\d+) certificates=(\d+) ',line)
        check(m,'AP',line)
        h,s,b,j,n,c=map(int,m.groups())
        r=tab[h,s,b,j]
        check(r['leaves']==n==sum(r[k] for k in ('step_cut','tree_cut','vertex_cut','corner_cut'))
              and c==r['trees']+r['contacts']+r['corner_cut'], 'AP',h,s,b,j)
    check({k:r['corner_cut'] for k,r in tab.items() if r['corner_cut']}==
          {(9,1,0,3):11560,(12,1,1,14):38221},'special bands')
    check((tot['bands'],tot['leaves'],tot['corner_cut'],tot['cells'])==(1120,259760564,49781,62897),'AP sums')
    check(counts[0]+sum(offset)+tot['leaves']==411544100,'all bands')
    sample=rows(DATA/'extra/sample.txt')
    check(sample[:2]==[s for s in rows(logs/'ap.txt') if ' 10:' in s], 'directional sample')
    proof=DATA/'trees'
    linux,apple=rows(DATA/'trees.log'),rows(proof/'darwin.log')
    for part in ('h3','ap','offset'):
        table_text=(proof/part/'summary.txt').read_text()
        for run in (linux,apple):
            check(table_text in '\n'.join(run)+'\n',part,'tree replay')
    archive=rows(proof/'export.log')[-1]
    check(archive in apple and re.fullmatch(r'verified streams 1249 bands 1264 bytes 350110207 [0-9a-f]{64}',
                                          archive), 'archived trees')
    check(apple[-1]=='tree verifier reports match the reference tables','tree comparisons')
    print('Box records 1264 bands,',counts[0]+sum(offset)+tot['leaves'],'leaves, 49781 directional leaves')


def mixed():
    folder=DATA/'mixed'
    core=runpy.run_path(str(HERE/'replay_mixed.py'))
    remaining=core['vertices']()
    counts=Counter()
    for line in rows(folder/'forms.txt'):
        a,b=line.split(' Y ')
        j,d,i,mid,*x=map(int,a.split())
        check(counts[j,d]==i and 2*mid==x[0]+x[-1],line)
        counts[j,d]+=1
        remaining[j,d].remove((tuple(x),tuple(map(int,b.split()))))
    check(not any(remaining.values()) and len(counts)==30 and sum(counts.values())==188,'vertex sets')
    check(rows(folder/'tilt.txt')==['tilt cells 292 peak 88'],'ratio rectangles')
    report=rows(folder/'summary.txt')
    check(len(report)==10,'mixed stages')
    prior={(j,d,-1):0 for j,d in counts}
    stages=[]
    agg=Counter()
    for level in range(8):
        src=folder/f'stage{level}.txt'
        digest=sha256(src.read_bytes()).hexdigest()
        if level==2:
            prior={(j,d,k):n for (j,d,_),n in prior.items() for k in range(counts[j,d])}
        records,intervals=Counter(),Counter()
        for line in rows(src):
            j,d,k,raw=line.split(' ',3)
            key=int(j),int(d),int(k)
            check(key in prior,level,line)
            records[key]+=1
            intervals[key]+=core['check_row'](raw)
        if level in (0,6):
            dims=Counter(int(line.split()[4]) for line in rows(src))
            check(dims==({0:63,1:2758,2:14404} if level==0 else {1:4,2:31}),level,'dimensions')
        if level==6:
            check(records=={(0,5,0):16,(0,5,1):19},'final vertex sets')
        metrics=Counter()
        seen=set()
        for line in rows(folder/f'group{level}.txt')[1:]:
            nums=list(map(int,line.split()))
            key=tuple(nums[:3])
            check(len(nums)==11 and min(nums[3:])>=0 and key not in seen and key in prior,level,line)
            check(nums[3]==prior[key] and nums[-2:]==[records[key],intervals[key]],level,line)
            metrics.update(dict(enumerate(nums[3:])))
            seen.add(key)
        check(seen==set(prior),level,'missing input group')
        speed,*_,batch=core['PLAN'][level]
        tasks=sum(max(1,(n+batch-1)//batch) for n in prior.values())
        expected=[level,speed,tasks,*(metrics[i] for i in range(8)),digest]
        check(report[level+1].split()==list(map(str,expected)),level,'summary')
        agg.update(metrics)
        stages.append((metrics[0],metrics[6],digest))
        prior=records
    check([v[1] for v in stages]==[17225,2788,2371,1424,683,44,35,0],'mixed remaining')
    stats=' '.join(str(agg[i]) for i in range(1,6))
    check(report[-1]==f'verified groups 30 chains 188 totals {stats} open 0','mixed total')
    check(stats=='136930 1131428 14742904 232440865 624854','mixed counters')
    check(rows(DATA/'extra/sample.txt')[2:4]==[rows(folder/'tilt.txt')[0],
          'stage 7 inputs 35 split 16 19 trials 31 probes 1913 over 0 open 0'], 'mixed sample')
    check(report[8].split()[3:11]==['35','35','31','84','1913','0','0','0'],'last stage')
    live=rows(DATA/'mixed.log')
    check(live[-1]==report[-1],'mixed log')
    check([line.split()[1:-2] for line in live if line.startswith('result ')]==
          [line.split()[:-1] for line in report[1:9]],'mixed log totals')
    print('Mixed 30 groups, 188 sets, 292 ratio cells, remaining',*(v[1] for v in stages))
    return stages


def observations(stages):
    p=DATA/'audit'
    tilt=rows(p/'tilt.txt')
    check(tilt[0]=='tilt cells 292 peak 88' and tilt[1].split()[2:4]==['292','292'], 'tilt replay')
    with (p/'audit.tsv').open(encoding='ascii') as f:
        audit=list(DictReader(f,delimiter='\t'))
    check(len(audit)==8, 'mixed review')
    total={}
    for level, row in enumerate(audit):
        check(int(row.pop('stage'))==level and
              (int(row.pop('input')),int(row.pop('remaining')),row.pop('sha256'))==stages[level],level)
        d={k:int(n) for k,n in row.items()}
        check(d['Paired.failed']==d['Paired.spatial']+d['Paired.preliminary']<=d['Paired.queries']
              and d['AngleAudit.drops']==d['AngleAudit.dropLine']+d['AngleAudit.dropPoint']
              and 2*d['Farkas.ranges']+d['Farkas.empty']<=d['Farkas.tried'],level,'observers')
        for k,n in d.items():
            total[k]=max(total.get(k,0),n) if k.endswith('.peak') else total.get(k,0)+n
    check(rows(p/'summary.txt')==[f'{k} {n}' for k,n in total.items()]+[
        'verified groups 30 chains 188 stages 8 open 0'],'observed totals')
    expected={'AngleAudit.clips':157197, 'AngleAudit.dropLine':46249, 'AngleAudit.dropPoint':2900,
              'Paired.failed':156895821, 'Paired.spatial':156402045, 'Paired.preliminary':493776,
              'Farkas.empty':160942, 'Farkas.ranges':18523373284}
    check(all(total[k]==v for k,v in expected.items()),'observer counts')
    check((DATA/'audit.log').read_text().endswith((p/'summary.txt').read_text()), 'observation log')
    print('Confirmed',total['Paired.failed'],'local infeasibility results,',total['Farkas.empty'],'empty cuts,',
          total['Farkas.ranges'],'range checks')


if __name__=='__main__':
    algebra()
    boxes()
    observations(mixed())
    check((DATA/'darwin.txt').read_bytes()==(DATA/'mixed/summary.txt').read_bytes(),'platforms')
    a=rows(DATA/'darwin.log')
    check(a[-1]==rows(DATA/'darwin.txt')[-1] and [l.split()[1:-2] for l in a if l.startswith('result ')]==
          [l.split()[:-1] for l in rows(DATA/'darwin.txt')[1:9]],'second platform log')
    print('Stored records agree. This is not a replay of the proof.')

