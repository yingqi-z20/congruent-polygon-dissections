"""Check rational angle cuts, discarded lines/points and interval endpoints.

The negative-center observer also validates every accepted four-row LP
conflict directly at the eight corners of the enclosing displacement box.
"""
from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path.insert(0,str(HERE))
from dual_poly import patch,check

FIELDS='intersections retained crossings lines points drops dropLine dropPoint ranges quotients conflicts'.split()
PATTERN='AngleAudit'+r' (\d+)'*len(FIELDS)
LOG=ROOT/'复核记录'/'十一边形'


def prepare(src):
    dst=src/'oddsmall'/'negative11'
    dst.mkdir(parents=True)
    for f in (ROOT/'oddsmall'/'negative11').glob('*.hpp'):
        shutil.copyfile(f,dst/f.name)
    shutil.copyfile(HERE/'angles_audit.hpp',dst/'angles_audit.hpp')
    return dst


def parse(s):
    rows=re.findall(PATTERN,s)
    check(len(rows)==1,s[-1000:])
    return list(map(int,rows[0]))


def negative(tmp,args):
    src=prepare(tmp)
    patch(src/'screen.hpp',src/'screen.hpp',[
        ('    return z;\n}', '    AngleAudit::clipped(v,r,1,z);\n    return z;\n}'),
        ('bool valid(const Region &v, bool half) {','bool admissible(const Region &v, bool half) {'),
        ('using Arc = pair<I, I>;',r'''bool valid(const Region &v, bool half) {
    bool ok=admissible(v,half);
    if(!ok) AngleAudit::excluded(v,false,half);
    return ok;
}
using Arc = pair<I, I>;''')])
    patch(src/'angles.hpp',src/'angles.hpp',[
        ('        must(lo <= hi);',r'''        must(lo <= hi);
        for(auto [x,y,w]:pts) AngleAudit::bounds(x,y,w,u,-v,2*K,lo,hi);'''),
        ('        return {int(u), int(v)};',r'''        AngleAudit::negative_fold(pts,int(u),int(v));
        return {int(u), int(v)};''')])
    patch(src/'base.hpp',src/'base.hpp',[
        ('#pragma once','#pragma once\n#include "angles_audit.hpp"'),
        ('        W x = 0, y = 0, z = 0, d = 0;',r'''        W x = 0, y = 0, z = 0, d = 0;
        array<I,4> weights{};'''),
        ('            x += W(r.x) * w;',r'''            weights[i]=w;
            x += W(r.x) * w;'''),
        ('        return d > 2 * mag(x) + 2 * mag(y) + mag(z);',r'''        bool ok=d > 2 * mag(x) + 2 * mag(y) + mag(z);
        if(ok) AngleAudit::conflict(rows,A,weights);
        return ok;''')])
    shutil.copyfile(ROOT/'oddsmall'/'negative11'/'verify.cpp',src/'verify.cpp')
    exe=src/'check'
    sp.run([args.cxx,'-std=c++17','-O3','-ffp-contract=off','-Wall','-Wextra',
            '-D_GLIBCXX_ASSERTIONS','-fno-sanitize-recover=all',
            '-fsanitize=address,undefined' if args.asan else '-fsanitize=undefined',
            src/'verify.cpp','-o',exe],check=True)
    proc=sp.run([exe],stdout=sp.PIPE,stderr=sp.PIPE,text=True)
    check(proc.returncode==0,proc.stderr[-2000:])
    check(proc.stdout==(LOG/'asan'/'negative.txt').read_text(),'negative replay')
    return [('negative',parse(proc.stderr))]


def positive(tmp,args):
    prepare(tmp)
    five=tmp/'five'
    for sub in ['mixed','positive']:
        folder=ROOT/'five'/sub
        for f in folder.rglob('*'):
            if f.suffix not in {'.cpp','.hpp','.proof','.txt','.py'} or not f.is_file():
                continue
            target=five/sub/f.relative_to(folder)
            target.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(f,target)
    shutil.copyfile(ROOT/'five'/'replay11.py',five/'replay11.py')
    shutil.copyfile(HERE/'angles_audit.hpp',five/'mixed'/'angles_audit.hpp')
    a=five/'mixed'/'angles.hpp'
    patch(a,a,[
        ('#pragma once','#pragma once\n#include "angles_audit.hpp"'),
        ('    Local::Fold fold(int R)const{','    Local::Fold rawfold(int R)const{'),
        ('    Arc bounds(int a,int b)const{',r'''    Local::Fold fold(int R)const{
        auto f=rawfold(R);
        AngleAudit::positive_fold(v,f);
        return f;
    }
    Arc bounds(int a,int b)const{'''),
        ('        ck(lo<=hi);',r'''        ck(lo<=hi);
        for(auto [x,y,w]:v) AngleAudit::bounds(x,y,w,a,b,F,lo,hi);'''),
        ('            if(A[i].valid())fn(A[i],i-1);',r'''            AngleAudit::clipped(v,r,i-1,A[i].v);
            if(A[i].valid())fn(A[i],i-1);
            else AngleAudit::excluded(A[i].v,true);''')])
    script=five/'positive'/'replay.py'
    patch(script,script,[('    tail = lines.pop()',r'''    stats=[x for x in res.stderr.splitlines() if x.startswith('AngleAudit ')]
    check(len(stats)==1,(tag,kind,res.stderr[-1000:]))
    os.write(1,('OBS '+kind+' '+tag+' '+stats[0]+'\n').encode('ascii'))
    tail = lines.pop()''')])
    out=tmp/'result'
    cmd=[sys.executable,'-I','-S','-B',script,'--jobs',str(args.jobs),
         '--cxx',args.cxx,'--out',out]
    if args.asan:
        cmd.append('--asan')
    if args.part=='tail':
        cmd.append('--only-tail')
    records=[]
    res=sp.Popen(cmd,cwd=tmp,stdout=sp.PIPE,text=True)
    for line in res.stdout:
        if line.startswith('OBS '):
            _,kind,tag,stats=line.split(' ',3)
            records.append((kind+'-'+tag[:2],parse(stats)))
        else:
            print(line.strip(),flush=True,file=sys.stderr)
    rc=res.wait()
    if rc!=0:
        for p in sorted(out.glob('*.err')):
            print(p.name,p.read_text()[-250:],file=sys.stderr)
        raise RuntimeError('positive replay')
    for name in ('trace.tsv','summary.txt','integer.txt'):
        check((out/name).read_bytes()==(ROOT/'five'/'positive'/'logs'/name).read_bytes(),name)
    check(len(records)==53+552+960+8,'positive counters')
    if args.part!='tail':
        for tag in ('04','13','14','22','23','24','31','32','33','34'):
            records.append(('base-'+tag,parse((out/(tag+'.err')).read_text())))
    return sorted(records)


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('--part',choices=['negative','positive','tail','all'],default='all')
    p.add_argument('--jobs',type=int,default=1)
    p.add_argument('--cxx',default='c++')
    p.add_argument('--asan',action='store_true')
    args=p.parse_args()
    check(args.jobs>0,'jobs')
    data=defaultdict(list)
    for label,fn in [('negative',negative),('positive',positive)]:
        if args.part not in ('all',label) and not (args.part=='tail' and label=='positive'):
            continue
        with TemporaryDirectory(prefix='rational-observer-') as name:
            for key,r in fn(Path(name),args):
                data[key].append(r)
    print('branch','processes',*FIELDS)
    for key,rows in data.items():
        print(key,len(rows),*map(sum,zip(*rows)))


if __name__=='__main__':
    main()
