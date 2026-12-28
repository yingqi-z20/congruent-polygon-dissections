"""Check 3D exclusions by nonnegative combinations of at most four rows.

Apply a small observer to temporary copies, then run the original drivers.
The chord test needs strict empty intersections. The positive-center scan
also uses ranges, for which we check both rounded endpoints throughout.
"""
import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
ARCHIVE=ROOT/'复核记录'/'十一边形'
COUNTS=r'Farkas empty (\d+) ranges (\d+) strictLow (\d+) retry (\d+) tried (\d+)'
FIELDS='empty ranges strictLow retry tried'.split()


def check(ok,detail):
    if not ok:
        raise RuntimeError(detail)


def patch(source,path,pairs):
    text=source.read_text()
    for a,b in pairs:
        check(text.count(a)==1,(source,a))
        text=text.replace(a,b)
    path.write_text(text)


def read_counts(text):
    nums=re.findall(COUNTS,text)
    check(len(nums)==1,text[-2000:])
    r=list(map(int,nums[0]))
    check(r[2]<=r[1] and r[0]+2*r[1]+r[3]<=r[4],r)
    return r


def chord(tmp,args):
    src=tmp/'chord.cpp'
    exe=tmp/'chord'
    patch(ROOT/'oddsmall'/'verify_chord11.cpp',src,[
        ('struct Poly {','#define CHECK_CHORD\n#include "farkas.hpp"\nstruct Poly {'),
        ('if (!low && !zero) return false;',
         'if (!low && !zero) { Farkas::empty(planes,v,f); return false; }')])
    sp.run([args.cxx,'-std=c++17','-O3','-ffp-contract=off','-Wall','-Wextra',
            '-D_GLIBCXX_ASSERTIONS','-fno-sanitize-recover=all',
            '-fsanitize=address,undefined' if args.asan else '-fsanitize=undefined',
            '-I',HERE,src,'-o',exe],check=True)

    def one(g):
        m,mode=g
        p=sp.run([exe,str(m),str(mode)],check=True,capture_output=True,text=True)
        return p.stdout,read_counts(p.stderr)

    cases=[(m,b) for m in range(1,5) for b in (0,1,-1) if m>1 or b==0]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        results=list(pool.map(one,cases))
    check(''.join(z[0] for z in results)==(ARCHIVE/'asan'/'chord.txt').read_text(),'chord summary')
    return [(f'chord-{m}-{b}',q) for (m,b),(_,q) in zip(cases,results)]


def prepare(tmp):
    five=tmp/'five'
    for sub in ['five/mixed','five/positive','oddsmall/negative11']:
        dest=tmp/sub
        for src in (ROOT/sub).rglob('*'):
            if not src.is_file() or src.suffix not in ['.hpp','.cpp','.txt','.proof','.py']:
                continue
            target=dest/src.relative_to(ROOT/sub)
            target.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(src,target)
    shutil.copyfile(ROOT/'five'/'replay11.py',five/'replay11.py')
    shutil.copyfile(HERE/'farkas.hpp',five/'mixed'/'farkas.hpp')
    poly=five/'mixed'/'poly.hpp'
    patch(poly,poly,[
        ('struct Poly{','#include "farkas.hpp"\nstruct Poly{'),
        ('if(yes.empty())return false;',
         'if(yes.empty()){Farkas::empty(planes,V,p);return false;}'),
        ('       for(auto &v:V){I w=v.approx(p);l=min(l,w);r=max(r,w);}',r'''       std::size_t left=0,right=0;
       for(std::size_t j=0;j<V.size();++j){
           I w=V[j].approx(p);
           if(w<l) left=j;
           if(w>r) right=j;
           l=min(l,w);r=max(r,w);
       }
       Farkas::bounds(planes,V,p,l-eps,r+eps,left,right);''')])
    replay=five/'positive'/'replay.py'
    patch(replay,replay,[
        ('    tail = lines.pop()',r'''    stats=[x for x in res.stderr.splitlines() if x.startswith('Farkas ')]
    check(len(stats)==1,(tag,kind,res.stderr[-1000:]))
    os.write(1,('OBS '+kind+' '+tag+' '+stats[0]+'\n').encode('ascii'))
    tail = lines.pop()''')])


def positive(tmp,args):
    prepare(tmp)
    out=tmp/'result'
    cmd=[sys.executable,'-I','-S','-B',tmp/'five'/'positive'/'replay.py',
         '--jobs',str(args.jobs),'--cxx',args.cxx,'--out',out]
    if args.asan:
        cmd.append('--asan')
    if args.part=='tail':
        cmd.append('--only-tail')
    # Each counter line reaches the pipe via one write, shorter than PIPE_BUF.
    records=[]
    res=sp.Popen(cmd,cwd=tmp,stdout=sp.PIPE,text=True)
    for line in res.stdout:
        if line.startswith('OBS '):
            _,kind,tag,stats=line.split(' ',3)
            records.append((kind+'-'+tag,read_counts(stats)))
        else:
            print(line.strip(),flush=True,file=sys.stderr)
    check(res.wait()==0,'positive replay')
    from csv import DictReader
    for name in ['integer.txt','summary.txt','trace.tsv']:
        check((out/name).read_bytes()==(ROOT/'five'/'positive'/'logs'/name).read_bytes(),name)
    expected=defaultdict(int)
    with (out/'trace.tsv').open() as f:
        for r in DictReader(f,delimiter='\t'):
            tag=r['pair']+'-'+r['row'].zfill(4)
            if int(r['resume']):
                expected['resume-'+tag]=1
            if int(r['scan_input']):
                # retry counts residual domains passed together to a single call.
                expected['scan-'+tag]=1+int(int(r['retry'])>0)
    actual=defaultdict(int)
    for name,row in records:
        actual[name]+=1
    check(expected==actual,('counter mismatch', sorted((k,expected.get(k),actual.get(k)) for k in set(expected)|set(actual) if expected.get(k)!=actual.get(k))[:10]))
    if args.part!='tail':
        for tag in ('04','13','14','22','23','24','31','32','33','34'):
            records.append(('base-'+tag,read_counts((out/(tag+'.err')).read_text())))
    return sorted(records)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--part',choices=['chord','tail','positive','all'],default='all')
    p.add_argument('--jobs',type=int,default=1)
    p.add_argument('--cxx',default='c++')
    p.add_argument('--asan',action='store_true')
    args=p.parse_args()
    check(args.jobs>0,'jobs')
    records=[]
    with TemporaryDirectory(prefix='poly-check-') as name:
        tmp=Path(name)
        if args.part in ('chord','all'):
            records.extend(chord(tmp,args))
        if args.part!='chord':
            records.extend(positive(tmp,args))
    print('branch','processes',*FIELDS,'combinations')
    groups=defaultdict(list)
    for label,row in records:
        if label.startswith(('scan-','resume-')):
            label=label[:label.rfind('-')]
        groups[label].append(row)
    groups['total']=[row for _,row in records]
    for k,v in groups.items():
        data=list(map(sum,zip(*v)))
        print(k,len(v),*data,data[0]+2*data[1])


if __name__=='__main__':
    main()
