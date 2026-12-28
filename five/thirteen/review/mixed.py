"""Re-evaluate every mixed stage and verify its observed integer decisions.

Use the archive of a fresh proof run (--records), or the one in this project.
No stage can be skipped. Groups and transitions are rebuilt here from the
initial subset problem. Indexing within a stage is verified as a multiset.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import re
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
from time import monotonic


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import observe
from observe import check


DEFAULT = HERE.parents[2]/'复核记录'/'十三边形'/'mixed'
SCHEDULE = [
    ('seed',3,0,32,175,6), (16,3,0,32,175,6), (32,3,4,40,190,6),
    (64,4,4,60,290,7), (128,4,4,78,360,8), (256,5,8,105,480,10),
    (512,5,8,145,600,12), (1024,6,8,180,700,14),
]
BATCH = (1, 15, 4, 2, 2, 1, 1, 8)
FIELDS = {
    'Paired': 'graphs queries failed X strip folded spatial preliminary conflict joint restarts nodes peak',
    'AngleAudit': 'clips retained crossings lines points drops dropLine dropPoint values quotients conflicts',
    'Farkas': 'empty ranges strictLow retry tried'
}


def statistics(s):
    d = {}
    for line in s.splitlines():
        w = line.split()
        check(w and w[0] in FIELDS, line[:500])
        name = w.pop(0)
        if name == 'Farkas':
            check(w[::2] == FIELDS[name].split(), w)
            w = w[1::2]
        cols = FIELDS[name].split()
        check(len(w) == len(cols) and all(y.isdecimal() for y in w), line)
        for col, n in zip(cols, w):
            k = name+'.'+col
            check(k not in d, k)
            d[k] = int(n)
    check(len(d) == sum(len(x.split()) for x in FIELDS.values()), s[:200])
    check(d['Paired.failed'] == d['Paired.spatial']+d['Paired.preliminary'] <= d['Paired.queries'], d)
    check(d['AngleAudit.drops'] == d['AngleAudit.dropLine']+d['AngleAudit.dropPoint'],d)
    check(2*d['Farkas.ranges']+d['Farkas.empty'] <= d['Farkas.tried'], d)
    return d


def merge(total, d):
    for name, val in d.items():
        if name.endswith('.peak'):
            total[name] = max(total[name], val)
        else:
            total[name] += val


def subsets(exe, db, out):
    # The length of the contact interval is at most five. Independently
    # generate all one-to-six element subsets, testing circular widths.
    family = defaultdict(set)
    for e in (0,1):
        for n in range(1,7):
            for cut in combinations(range(e,26,2),n):
                if not any(all((w-k)%26 <= 10 for w in cut) for k in cut):
                    continue
                absent = tuple(k for k in range(e,14,2) if k not in cut and -k%26 not in cut)
                if not absent or absent[0] != e or absent[-1] >= 10:
                    continue
                d = (cut[-1]-cut[0])//2
                check(d and 5-absent[-1]//2 <= d <= 5, cut)
                family[absent[-1],d].add((cut,absent))
    check(len(family)==30 and sum(map(len,family.values()))==188, family.keys())
    records = sp.run([exe,'forms'], text=True,capture_output=True,check=True)
    statistics(records.stderr)
    check(records.stdout == (db/'forms.txt').read_text(), 'forms')
    counts = Counter()
    for text in records.stdout.splitlines():
        one,two = text.split(' Y ')
        j,d,i,m,*v = map(int,one.split())
        check(i==counts[j,d] and 2*m==v[0]+v[-1], text)
        family[j,d].remove((tuple(v),tuple(map(int,two.split()))))
        counts[j,d]+=1
    check(not any(family.values()),'missing contacts')
    tilt = sp.run([exe,'tilt'], text=True,capture_output=True,check=True)
    check(tilt.stdout==(db/'tilt.txt').read_text(), 'tilt')
    d = statistics(tilt.stderr)
    check(d['Paired.queries']==d['Paired.failed']==292,d)
    (out/'tilt.txt').write_text(tilt.stdout+tilt.stderr)
    return counts


def model(s):
    j,d,i,left = s.split(' ',3)
    return (int(j),int(d),int(i)),left


def tasks(level, prior, counts):
    if not level:
        for j,d in sorted(counts):
            yield (j,d,-1),[]
        return
    queue = defaultdict(list)
    for text in prior:
        (j,d,i),args = model(text)
        if level<=2:
            check(i==-1,text)
        else:
            check(0<=i<counts[j,d],text)
        for new in (range(counts[j,d]) if level==2 else [i]):
            queue[j,d,new].append(args)
    size = BATCH[level]
    for name,rows in sorted(queue.items()):
        for i in range(0,len(rows),size):
            yield name, rows[i:i+size]


def run(exe, dbase, out, jobs):
    counts = subsets(exe, dbase, out)
    prior, total, started = [], Counter(), monotonic()
    lines = (dbase/'summary.txt').read_text().splitlines()
    keys = [k+'.'+s for k,v in FIELDS.items() for s in v.split()]
    with (out/'audit.tsv').open('x') as book, ThreadPoolExecutor(jobs) as pool:
        print('stage','input','remaining','sha256',*keys,sep='\t',file=book)
        for level,settings in enumerate(SCHEDULE):
            target = (dbase/f'stage{level}.txt').read_bytes()
            row = lines[level+1].split()
            check(int(row[0])==level and row[1]==str(settings[0]) and
                  sha256(target).hexdigest()==row[-1],level)
            raw = target.decode('ascii').splitlines()
            check(len(raw)==int(row[-3]) and bool(raw)==(level<7),level,row)
            queue = list(tasks(level,prior,counts))
            n = sum(len(v) for _,v in queue)
            check(n==int(row[3]) and queue,level,n)
            print('level',level,'records',n,'calls',len(queue),flush=True)

            def one(task):
                key, batch = task
                j,d,i = key
                speed,r,edges,cap,k,g = settings
                cmd = list(map(str,(exe,j,d,speed,r,edges,cap,k,i,0,g)))
                if batch:
                    cmd.append('resume')
                v = sp.run(cmd,input=''.join(s+'\n' for s in batch),text=True,capture_output=True)
                check(v.returncode in (0,1),key,batch[:1],v.returncode,v.stderr[-1800:])
                data = v.stdout.splitlines()
                last = data.pop()
                pattern = (rf'scan {j} {d} idx {i} forms {counts[j,d] if i==-1 else 1} '
                           rf'jobs {len(batch) or 1} domains (\d+) trials (\d+) nodes (\d+) '
                           rf'probes (\d+) over (\d+) open {len(data)} cpu [0-9.e+-]+')
                found = re.fullmatch(pattern,last)
                check(found and v.returncode==int(bool(data)),key,last)
                metrics = tuple(map(int,found.groups()))
                stat = statistics(v.stderr)
                check(stat['Paired.queries']>=metrics[3]>=stat['Paired.spatial'],key)
                return [f'{j} {d} {i} {s}' for s in data],stat,metrics

            observed, stats = Counter(), Counter()
            nums = (0,)*5
            futures = [pool.submit(one,t) for t in queue]
            for pos, future in enumerate(as_completed(futures),1):
                data,ds,metrics = future.result()
                observed.update(data)
                merge(stats,ds)
                nums=tuple(a+b for a,b in zip(nums,metrics))
                if pos%400==0:
                    print('progress',level,pos,'/',len(queue),round(monotonic()-started),flush=True)
            check(observed == Counter(raw),level,'wrong output multiset')
            check(tuple(map(int,row[4:9]))==nums,level,nums,row)
            merge(total,stats)
            print(level,n,len(raw),row[-1],*(stats[k] for k in keys),sep='\t',file=book,flush=True)
            print('checked',level,'remaining',len(raw),'elapsed',round(monotonic()-started,2),flush=True)
            prior=raw
    check(not prior and total['Farkas.empty'] and total['Paired.spatial'],'incomplete')
    with (out/'summary.txt').open('x') as f:
        for k in keys:
            print(k,total[k],file=f)
        print('verified groups 30 chains 188 stages 8 open 0',file=f)
    print((out/'summary.txt').read_text(),end='')


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--records',type=Path,default=DEFAULT)
    parser.add_argument('--jobs',type=int,default=1)
    parser.add_argument('--cxx',default='c++')
    parser.add_argument('--asan',action='store_true')
    args=parser.parse_args()
    check(args.jobs>=1,'jobs')
    args.out.mkdir(parents=True,exist_ok=False)
    with TemporaryDirectory(prefix='p13-observe-') as temp:
        work=Path(temp)
        src=observe.prepare(work)
        flags=['-Wall','-Wextra','-std=c++17','-O3','-ffp-contract=off',
               '-D_GLIBCXX_ASSERTIONS','-fno-sanitize-recover=all',
               '-fsanitize=address,undefined' if args.asan else '-fsanitize=undefined']
        exe=work/'checker'
        sp.run([args.cxx,*flags,src,'-o',exe],check=True)
        run(exe,args.records,args.out,args.jobs)


if __name__=='__main__':
    main()

