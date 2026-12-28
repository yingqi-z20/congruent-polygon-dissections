"""Verify real local occupancy failures. Build only from temporary sources."""
from argparse import ArgumentParser
from collections import Counter,defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import shutil
import subprocess as sp
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from dual_poly import patch,check,ROOT,ARCHIVE
import transfer as tr

FIELDS=('graphs queries failed rootX strip folded extra force conflict joint restarts nodes maxnodes').split()


def build(args,src,dst,*flags):
    sp.run([args.cxx,'-std=c++17','-O3','-ffp-contract=off','-Wall','-Wextra',
            '-D_GLIBCXX_ASSERTIONS','-fno-sanitize-recover=all',
            '-fsanitize=address,undefined' if args.asan else '-fsanitize=undefined',
            '-I',HERE,*flags,src,'-o',dst],check=True)


def parse(proc):
    check(proc.returncode in (0,1),(proc.returncode,proc.stderr[-500:]))
    hits=re.findall(r'^Paired'+r' (\d+)'*len(FIELDS)+'$',proc.stderr,re.M)
    check(len(hits)==1,proc.stderr[-900:])
    d=Counter(dict(zip(FIELDS,map(int,hits[0]))))
    check(d['queries']>=d['failed']>=max(d['rootX'],d['strip']+d['folded'])
          and d['nodes']>=d['maxnodes'],d)
    return d


def controls(args,work):
    for group in ['negative','positive']:
        flags=['-DOUTER'] if group=='negative' else []
        out=work/group
        build(args,HERE/'paired_test.cpp',out,*flags)
        p=sp.run([out],text=True,capture_output=True,check=True)
        d=parse(p)
        check(d['queries']==8192 and d['failed']>0 and d['rootX']>0,(group,d))
        print(p.stdout,end='')


def negative(args,work):
    for p in (ROOT/'oddsmall'/'negative11').glob('*.hpp'):
        shutil.copyfile(p,work/p.name)
    src=work/'local.hpp'
    patch(src,src,[
        ('struct Local {',r'''struct Local;
namespace Paired {
    static bool observed(const Local&,int,bool,bool,const vector<int>&);
}
struct Local {'''),
        ('    template <class F> bool test(bool X, F enabled) {',r'''    template <class F> bool test(bool X, F enabled) {
        bool value=original_test(X,enabled);
        return Paired::observed(*this,R,X,value,en);
    }
    template <class F> bool original_test(bool X, F& enabled) {''')])
    with src.open('a') as f:
        f.write('\n#define OUTER\n#include "paired.hpp"\n#undef OUTER\n')
    shutil.copyfile(ROOT/'oddsmall'/'negative11'/'verify.cpp',work/'negative.cpp')
    build(args,work/'negative.cpp',work/'negative')
    p=sp.run([work/'negative'],capture_output=True,text=True)
    data=parse(p)
    check(p.returncode==0 and p.stdout==(ARCHIVE/'asan'/'negative.txt').read_text(),'negative output')
    check(data['failed']>0 and data['rootX']>0 and data['strip']>0,data)
    return [('negative',data)]


def build_positive(work,args):
    for sub in ('mixed','positive'):
        path=work/sub
        path.mkdir()
        for p in (ROOT/'five'/sub).glob('*.hpp'):
            shutil.copyfile(p,path/p.name)
    mixed=work/'mixed'
    for base in ['verify','resume']:
        shutil.copyfile(ROOT/'five'/'mixed'/(base+'.cpp'),mixed/(base+'.cpp'))
    shutil.copyfile(ROOT/'five'/'positive'/'scan.cpp',work/'positive'/'scan.cpp')
    logic=mixed/'logic.hpp'
    patch(logic,logic,[
        ('struct Logic:Local {','#include "paired.hpp"\nstruct Logic:Local {\n    int audit_radius;'),
        ('Local(r,f),off(cn)','Local(r,f),audit_radius(r),off(cn)'),
        ('    template<class F> bool run(F allowed,int root=-1){',r'''    template<class Func> bool run(Func allowed,int root=-1){
        ck(root==-1||root==0);
        vector<int> ban(cn);
        bool ans=original_run([&](int i){
            bool ok=allowed(i);
            if(!ok)ban[i]=1;
            return ok;
        },root);
        return Paired::observed(*this,audit_radius,root==0,ans,ban);
    }
    template<class Func> bool original_run(Func allowed,int root){''')])
    place=mixed/'place.hpp'
    patch(place,place,[
        ('    Atom(int R,Fold f):Logic(R,f),con(cn){}',r'''    vector<int> audit_ban;
    Atom(int R,Fold f):Logic(R,f),con(cn),audit_ban(cn){}
    void refute()const{
        Paired::check_one(*this,audit_radius,audit_ban,X);
    }
    bool audit_remove(int i){
        if(!audit_ban[i])setv(audit_ban[i],1);
        bool ok=forbid(i);
        if(!ok){++Paired::stats.conflict;refute();}
        return ok;
    }
    bool audit_pick(int i){
        if(!X){
            ++Paired::stats.force;
            vector<int> ban=audit_ban;
            ban[i]=1;
            Paired::check_one(*this,audit_radius,ban,false);
        }else ck(i==0);
        bool ok=occupy(i);
        if(!ok){++Paired::stats.conflict;refute();}
        return ok;
    }'''),
        ('        g=&grid;t=tt;', '        fill(audit_ban.begin(),audit_ban.end(),0);\n        g=&grid;t=tt;'),
        ('!g->allow(i)&&!forbid(i)','!g->allow(i)&&!audit_remove(i)'),
        ('!occupy(0)','!audit_pick(0)'),
        ('cut)&&!forbid(i)','cut)&&!audit_remove(i)'),
        ('bool r=search(0);back(k);',
         'bool r=search(0);back(k);\n        if(!r){++Paired::stats.extra;refute();}')])
    joint=mixed/'joint.hpp'
    patch(joint,joint,[
        ('struct Joint{','#include "paired_positive.hpp"\nstruct Joint{'),
        ('        return ans!=-1;', '        if(ans==-1)Paired::refute_joint(L);\n        return ans!=-1;'),
        ('!h.forbid(u)','!h.audit_remove(u)'),
        ('node->forbid(col)','node->audit_remove(col)'),
        ('!h.forbid(i)','!h.audit_remove(i)'),
        ('!h.occupy(v)','!h.audit_pick(v)')])
    if args.part!='tail':
        build(args,mixed/'verify.cpp',work/'verify')
    if args.part!='base':
        build(args,mixed/'resume.cpp',work/'resume')
        build(args,work/'positive'/'scan.cpp',work/'scan')


def positive(args,work):
    build_positive(work,args)
    logs=ROOT/'five'/'mixed'/'logs'
    known={}
    for line in (logs/'通过.txt').read_text().splitlines():
        m=re.fullmatch(r'm=([0-3]) d=([1-4]) blocks \d+ .+ open 0 depth \d+ cpu [0-9.]+',line)
        check(m,line)
        key=''.join(m.groups())
        check(key not in known,key)
        known[key]=line+'\n'
    check(set(known)=={'14','22','23','24','31','32','33','34'},list(known))
    def base(k):
        limit={'04':16,'13':64}.get(k,256)
        p=sp.run([work/'verify',*k,str(limit),'5','6'],capture_output=True,text=True)
        data=parse(p)
        clean=lambda z:re.sub(r'cpu [0-9.]+','cpu -',z)
        reference=known[k] if k in known else (logs/(k+'.txt')).read_text()
        check(p.returncode==int(k in ['13','04']) and
              clean(p.stdout)==clean(reference),('base',k,p.stdout[-200:]))
        print('checked base',k,'queries',data['queries'],'joint',data['joint'],
              'nodes',data['nodes'],file=sys.stderr,flush=True)
        return 'base-'+k,data

    results=[]
    if args.part!='tail':
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            results=list(pool.map(base,['13','04','22','14','23','24','31','32','33','34']))
    if args.part=='base':
        return sorted(results)
    records=tr.originals()
    parents=defaultdict(list)
    for line in tr.PATH.read_text().splitlines()[1:]:
        key,num,stage,i,payload=line.split('\t')
        check(int(i)==len(parents[key,num,stage])+1,line)
        parents[key,num,stage].append(payload)

    def tail(item):
        r,line,_=item
        k=r['pair']
        idx=r['row']
        sub=[]
        agg=Counter()
        def stage(prog,opts,cells,expected):
            p=sp.run([work/prog,*opts.split()],input='\n'.join(cells)+'\n',
                     capture_output=True,text=True)
            data=parse(p)
            lines=p.stdout.splitlines()
            check(p.returncode==int(bool(expected)) and lines[:-1]==expected,(prog,k,idx))
            name='subset m=0 d=4 jobs 1 blocks [0-9]+ trials [0-9]+'
            if prog=='scan':
                name=f'scan m {k[0]} jobs {len(cells)}'+''.join(rf' {x} (\d+)' for x in tr.COUNTERS)
            m=re.fullmatch(name+rf' open {len(expected)} cpu [0-9.]+',lines[-1])
            check(m,(prog,k,idx,lines[-1]))
            agg.update(dict(zip(tr.COUNTERS,map(int,m.groups()))))
            sub.append((prog+'-'+k,data))

        first=[line]
        if int(r['resume']):
            first=parents[k,idx,'resume']
            stage('resume','0 4 64 7 9',[line],first)
        if first:
            more=parents[k,idx,'retry']
            stage('scan','0 128 3 8 88 200' if k=='04' else '1 64 3 8 50 128',first,more)
            if more:
                stage('scan','1 128 4 8 130 300',more,[])
        check(all(int(r[t])==agg[t] for t in tr.COUNTERS),(r,agg))
        return sub
    batches=[]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for j,r in enumerate(pool.map(tail,records),1):
            batches.extend(r)
            if j%200==0 or j in (588,len(records)):
                print('checked rows',j,file=sys.stderr,flush=True)
    check(Counter(k for k,_ in batches)=={'resume-04':53,'scan-04':552,'scan-13':968},'counts')
    return sorted(results+batches)


def report(results):
    groups=defaultdict(list)
    for tag,data in results:
        groups[tag].append(data)
    groups['total']=[data for _,data in results]
    print('group processes',*FIELDS)
    for key,group in groups.items():
        print(key,len(group),*((max if name=='maxnodes' else sum)(d[name] for d in group)
                                for name in FIELDS))


if __name__=='__main__':
    a=ArgumentParser(description=__doc__)
    a.add_argument('--part',choices=['negative','positive','base','tail','test','all'],default='all')
    a.add_argument('--jobs',type=int,default=1)
    a.add_argument('--asan',action='store_true')
    a.add_argument('--cxx',default='c++')
    args=a.parse_args()
    check(args.jobs>0,'jobs')
    results=[]
    with TemporaryDirectory(prefix='paired-trace-') as name:
        work=Path(name)
        if args.part=='test':
            controls(args,work)
            sys.exit(0)
        if args.part in ('all','negative'):
            results+=negative(args,work)
        if args.part!='negative':
            results+=positive(args,work)
    report(results)
