"""Reconstruct boundary-source failures in the two positive-center tails.

Takes input cells from the reviewed transfer table. Use transfer.py --replay
to regenerate that table independently before using this observer.
"""
import argparse
from contextlib import redirect_stdout
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import transfer as tr
from dual_poly import patch,check

FIELDS=('grids keys probes rejected decisions empty axis triple mandatory nodes '
        'forbidden angular supports turns mirrors loose tight always listed').split()


def compile_scan(work,args):
    src=tr.ROOT/'five'/'positive'
    dest=work/'positive'
    dest.mkdir()
    (work/'mixed').mkdir()
    for d in ['positive','mixed']:
        for p in (src.parent/d).glob('*.hpp'):
            shutil.copyfile(p,work/d/p.name)
    patch(src/'edge.hpp',dest/'edge.hpp',[
        ('struct Search:Logic{',r'''struct Search;
struct Cover;
namespace Boundary{
   static void start(const Cover&,int);
   static void reset();
   static void rejected(Test,Cut);
   static bool point(const Search&,bool);
   static bool finish(const Why&,bool);
}
struct Search:Logic{'''),
        ('if(ctr->eval(a)>margin&&dom->range(a).first>0)return false;',
         'if(ctr->eval(a)>margin&&dom->range(a).first>0){Boundary::rejected(z,a);return false;}'),
        ('if(dom->range(b).first<=0)why->add(b);',
         'if(dom->range(b).first<=0)why->add(b);\n        Boundary::rejected(z,b);'),
        ('        ck(serial<2000000000);',r'''        Boundary::reset();
        return Boundary::point(*this,tryOriginal(s,isvertex,complete,index));
    }
    bool tryOriginal(Sample s,bool isvertex,bool complete,int index){
        ck(serial<2000000000);'''),
        ('   bool proof(int key,Why &e){',r'''   bool proof(int key,Why &e){
       Boundary::start(*this,key);
       return Boundary::finish(e,proofOriginal(key,e));
   }
   bool proofOriginal(int key,Why &e){''')])
    patch(src/'scan.cpp',dest/'scan.cpp',[
        ('#include "shift.hpp"','#include "shift.hpp"\n#include "boundary.hpp"'),
        ('       Cover sub(C,V,h);','       Boundary::grid.build(V,h,R);\n       Cover sub(C,V,h);')])
    if args.faults:
        # Deliberate mistakes exclusively in this temporary build. Catch
        # exceptions in-process to distinguish expected rejection from a crash.
        scan=dest/'scan.cpp'
        edge=dest/'edge.hpp'
        patch(scan,scan,[
            ('#include "edge.hpp"','static int mistake;\n#include "edge.hpp"'),
            ('Boundary::grid.build(V,h,R);',
             'if(mistake==8)g.range[0]={F,F};\n       Boundary::grid.build(V,h,R);'),
            ('int main(int argc,char**argv){','int run_test(int argc,char**argv){')])
        with scan.open('a') as f:
            f.write(r'''
int main(int argc,char **argv){
    mistake=atoi(argv[argc-1]);
    try{return run_test(argc-1,argv);}
    catch(const std::logic_error& exc){cerr<<exc.what()<<"\n";return 9;}
}
''')
        patch(edge,edge,[
            ('return key==11*DEN/2||!', 'return key==11*DEN/2||mistake==1||!'),
            ('if(h.tryPoint({key,true,ell}))','if(h.tryPoint({key+(mistake==2),true,ell}))'),
            ('        return Boundary::point(*this,tryOriginal(s,isvertex,complete,index));',
             r'''        bool ok=tryOriginal(s,isvertex,complete,index);
        if(mistake==3)Boundary::reset();
        if(mistake==7&&ok){fill(seen.begin(),seen.end(),0);ok=false;}
        return Boundary::point(*this,ok);'''),
            ('Boundary::rejected(z,a);',
             'if(mistake==4)z.p.x+=11;if(mistake==5)a.v-=U;Boundary::rejected(z,a);'),
            ('        Boundary::rejected(z,b);',
             '        if(mistake==4)z.p.x+=11;\n        if(mistake==5)b.v-=U;\n        Boundary::rejected(z,b);'),
            ('       return Boundary::finish(e,proofOriginal(key,e));',r'''       bool ok=proofOriginal(key,e);
       if(mistake==6)e.v.clear();
       return Boundary::finish(e,ok);''')])
    cmd=[args.cxx,'-std=c++17','-O3','-ffp-contract=off','-Wall','-Wextra',
         '-D_GLIBCXX_ASSERTIONS','-fsanitize=address,undefined' if args.asan else
         '-fsanitize=undefined','-fno-sanitize-recover=all','-I',HERE,dest/'scan.cpp',
         '-o',work/'scan']
    sp.run(cmd,check=True)


def mutations(work,records):
    cmd=[work/'scan',*'0 128 3 8 88 200'.split()]
    data=records[0][1]+'\n'
    normal=sp.run([*cmd,'0'],input=data,text=True,capture_output=True)
    check(normal.returncode==0 and ' open 0 cpu ' in normal.stdout and
          normal.stderr.startswith('Boundary '),'unmodified control')
    expected=['sources incomplete','source parameters','unsupported forbidden column',
              'unsupported forbidden column','insufficient plane slack','source alternative lost',
              'assignment survives','angle lost']
    for i,hint in enumerate(expected,1):
        p=sp.run([*cmd,str(i)],input=data,text=True,capture_output=True)
        check(p.returncode==9 and ('boundary check: '+hint+'\n') in p.stderr,
              (i,p.returncode,p.stderr[-900:]))
    print('boundary intentional faults rejected',len(expected))


def one(exe,key,rno,line,again):
    opts=('0 128 3 8 88 200' if key=='04' else
          '1 128 4 8 130 300' if again else '1 64 3 8 50 128')
    p=sp.run([exe,*opts.split()],input=line+'\n',text=True,capture_output=True)
    ctx=(key,rno,again,p.returncode,p.stderr[-800:])
    out=p.stdout.splitlines()
    check(out and p.returncode==int(len(out)>1),ctx)
    pat=f'scan m {key[0]} jobs 1'+''.join(rf' {k} (\d+)' for k in tr.COUNTERS)
    match=re.fullmatch(pat+rf' open {len(out)-1} cpu [0-9.]+',out[-1])
    check(match,(ctx,out[-1]))
    data=Counter(dict(zip(tr.COUNTERS,map(int,match.groups()))))
    match=re.fullmatch('Boundary'+r' (\d+)'*len(FIELDS)+'\n',p.stderr)
    check(match,ctx)
    s=Counter(dict(zip(FIELDS,map(int,match.groups()))))
    check(s['probes']==data['probes'] and s['grids']<=data['domains'],ctx)
    check(s['axis']+s['triple']+s['mandatory']==s['decisions'] and
          s['probes']>=s['rejected']>=s['mandatory']+2*s['axis']+3*s['triple'] and
          s['probes']-s['rejected']==s['keys']-s['decisions'] and
          s['empty']<=s['decisions'] and s['empty']<=data['nodes'],ctx)
    n=s['supports']+s['turns']+s['mirrors']
    check(n==s['tight']+s['loose']==s['always']+s['listed'] and
          n+s['angular']==s['forbidden'],ctx)
    s['calls']=1
    return out[:-1],data,s


def run(work,items,parents,args):
    def verify(item):
        r,line,_=item
        key=r['pair']
        n=r['row']
        children=parents[key,n,'resume'] if int(r['resume']) else [line]
        check(len(children)==int(r['scan_input']),(key,n))
        result=Counter()
        first=Counter()
        second=Counter()
        retry=[]
        for source in children:
            more,data,s=one(work/'scan',key,n,source,False)
            result.update(data)
            first.update(s)
            retry.extend(more)
        check(retry==parents[key,n,'retry'],(key,n,'retry'))
        for source in retry:
            more,data,s=one(work/'scan',key,n,source,True)
            check(not more,(key,n,'final'))
            result.update(data)
            second.update(s)
        check(all(result[k]==int(r[k]) for k in tr.COUNTERS),(key,n,r,result))
        return key,first,second

    total=defaultdict(Counter)
    tests=items if not args.sample else [items[k-1] for k in (1,13,260,333,400,570,589,596,601,880,1518)]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for i,(key,a,b) in enumerate(pool.map(verify,tests),1):
            total[key].update(a)
            total['retry'].update(b)
            total['total'].update(a)
            total['total'].update(b)
            if i in (588,len(tests)) or not i%150:
                print('checked',i,'of',len(tests),file=sys.stderr,flush=True)
    header=['calls',*FIELDS]
    if args.row:
        print('selected rows only',*(r['pair']+'/'+r['row'] for r,_,_ in tests))
        check(total['total']['calls']==sum(int(r['scan_input'])+int(r['retry'])
                                              for r,_,_ in tests),'selected calls')
    elif args.sample:
        print('sample only')
    else:
        check([total[t]['calls'] for t in ['04','13','retry','total']]==[627,960,12,1599],total)
    print('group',*header)
    for k in ['04','13','retry','total']:
        print(k,*(total[k][a] for a in header))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--jobs',type=int,default=1)
    p.add_argument('--cxx',default='c++')
    mode=p.add_mutually_exclusive_group()
    tr.row_flag(mode)
    mode.add_argument('--sample',action='store_true')
    mode.add_argument('--faults',action='store_true')
    p.add_argument('--asan',action='store_true')
    args=p.parse_args()
    check(args.jobs>0,args.jobs)
    records=tr.originals()
    table=tr.PATH.read_bytes().decode('ascii')
    with redirect_stdout(sys.stderr):
        tr.summarize(records,table)
    if args.row:
        records=tr.select(records,args.row)
    parents=defaultdict(list)
    for row in table.splitlines()[1:]:
        key,num,phase,j,line=row.split('\t')
        parents[key,num,phase].append(line)
    with TemporaryDirectory(prefix='boundary-trace-') as td:
        compile_scan(Path(td),args)
        if args.faults:
            mutations(Path(td),records)
        else:
            run(Path(td),records,parents,args)
