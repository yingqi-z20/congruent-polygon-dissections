"""Recheck the independent tests and stored summaries from the project root.

Run with -I -S -B. No third-party Python packages. Add --cpp to compare the
local-search routines with direct enumeration (a C++17 compiler is needed).
These checks complement the full geometric replay in ../replay11.py.
"""
import argparse
from collections import Counter
from csv import DictReader
import re
import subprocess as sp
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EVIDENCE = ROOT/'复核记录'/'十一边形'
NEAR = HERE.parent/'positive'
PY = [sys.executable, '-I', '-S', '-B']


def require(ok,detail):
    if not ok:
        raise RuntimeError(detail)


def output(cmd):
    return sp.run(cmd,cwd=ROOT,stdout=sp.PIPE,check=True).stdout


def compare(name, data):
    file=EVIDENCE/name
    require(data==file.read_bytes(),('stored output differs',name))
    print('agrees', name, flush=True)


def mutations(temp, prefix):
    if prefix=='negative':
        cmd=PY+[HERE/'check_negative.py']
        proof=HERE/'negative.proof'
    else:
        cmd=PY+[NEAR/'check_near.py']+(['--uniform'] if prefix=='uniform' else [])
        proof=NEAR/'logs'/(prefix+'.proof')
    lines=proof.read_text(encoding='ascii').splitlines()
    def first(tag):
        return next(i for i,line in enumerate(lines) if line.startswith(tag+' '))
    col=first('C')
    leaf=first('F')
    rule=first('R')
    tests=[
        ('truncated',len(lines)-1,None,'StopIteration'),
        ('duplicate face',lines.index('B 0 1'),'B 0 -1','face'),
        ('wrong neighborhood',0,'A 0 1 -1','(1, 0, 0, 4, -1)' if prefix=='negative' else 'neighborhood'),
        ('weak multiplier',leaf,'F 0 1','weak certificate'),
        ('missing columns',col,' '.join(lines[col].split()[:2]),'unproved choice' if prefix=='negative' else 'invalid disjunction'),
        ('negative reference',rule,'R -1','(-1,)'),
        ('trailing line',len(lines),'F 0 1','trailing record' if prefix=='negative' else 'extra records'),
        ('zero multiplier',leaf,'F 3 0','(3, 0)'),
        ('duplicated column',col,lines[col]+' '+' '.join(lines[col].split()[2:5]),
         'duplicate column'),
        ('future reference',col,'R 0','(0,)'),
        ('row out of range',leaf,'F 1000000 1','(1000000, 1)'),
    ]
    for label,i,replacement,hint in tests:
        corrupted=lines[:i]+([] if replacement is None else [replacement])+lines[i+1:]
        filename=temp/(prefix+'-fault.proof')
        filename.write_text('\n'.join(corrupted)+'\n',encoding='ascii')
        r=sp.run(cmd+[filename],cwd=ROOT,capture_output=True,text=True)
        error=r.stderr.strip().splitlines()
        require(r.returncode==1 and error and hint in error[-1],
                (prefix,label,r.returncode,error[-1:]))
    print(prefix, 'intentional faults rejected',len(tests),flush=True)


def archive():
    def body(f):
        return re.sub(r'cpu [0-9.]+','cpu -',f.read_text())
    for name in ('rot','ap','chord','negative','offset','ap_count','h3'):
        original=EVIDENCE/'cpp'/(name+'.txt')
        if name=='h3':
            original=EVIDENCE/'h3顺序.txt'
        for platform in ('asan','linux-clang'):
            require(body(original)==body(EVIDENCE/platform/(name+'.txt')),(name,platform))
    for name in ('negative','h3'):
        require(body(EVIDENCE/(name+'本机.txt'))==body(EVIDENCE/'asan'/(name+'.txt')),name)
    a=body(EVIDENCE/'cpp'/'cpp.txt')
    b=body(EVIDENCE/'asan'/'cpp.txt')
    require(a.replace('h3 bands 16 leaves 1730902','h3 bands 16 leaves 1723552')==b,'ASan summary')
    require('completed 924 of 924' in body(EVIDENCE/'前置地址检查.txt'),'ASan tasks')
    require(b==body(EVIDENCE/'linux-clang'/'cpp.txt'),'Clang summary')
    require('completed 924 of 924' in body(EVIDENCE/'提取复算前置.txt'),'Clang tasks')
    # The native replay started with an extracted package. Check that the
    # task counts, summary rows and all ten parent outputs still agree.
    full=body(EVIDENCE/'本机全链.txt')
    require(full.startswith('completed 10 of 10\n') and full.count('completed 10 of 10\n')==2
            and 'completed 924 of 924\n'+b in full and 'tail 1548 of 1548\n' in full
            and (NEAR/'logs'/'summary.txt').read_text() in full
            and re.search(r'success all ten groups [0-9.]+ s\nsuccess all [0-9.]+ s\n\Z',full), 'native replay')
    base=sorted(s[3:] for s in full.splitlines() if re.match(r'^\d\d m=',s))
    require(len(base)==10 and '\n'.join(base)+'\n'==body(EVIDENCE/'clang.txt'), 'ten parent groups')
    print('GCC, address-check and Clang records agree after fixing h3 trial order',flush=True)


def observers():
    # Fast structural checks only. Reconstruct the actual inequalities with
    # dual_poly.py, angles_trace.py, boundary_trace.py and paired_trace.py.
    base=['04','13','14','22','23','24','31','32','33','34']
    expected=Counter({'base-'+k:1 for k in base})
    retry,calls,probes=Counter(),Counter(),Counter()
    with (NEAR/'logs'/'trace.tsv').open() as f:
        for r in DictReader(f,delimiter='\t'):
            calls[r['pair']]+=int(r['scan_input'])
            calls['retry']+=int(r['retry'])
            probes[r['pair']]+=int(r['probes'])
            if int(r['resume']):
                expected['resume-'+r['pair']]+=1
            if int(r['scan_input']):
                expected['scan-'+r['pair']]+=1
            if int(r['retry']):
                require(int(r['scan_input'])>0,r)
                retry[(r['pair'],int(r['retry']))]+=1
                expected['scan-'+r['pair']]+=1
    require(retry=={('13',1):4,('13',2):4},retry)
    chord={f'chord-{m}-{j}':1 for m in range(1,5) for j in ([0] if m==1 else [0,1,-1])}

    def read(name,field='branch'):
        with (EVIDENCE/(name+'.txt')).open() as f:
            data=list(DictReader(f,delimiter=' '))
        rows={}
        for r in data:
            key=r.pop(field)
            require(key not in rows,(name,key))
            rows[key]={k:int(v) for k,v in r.items()}
            require(all(x>=0 for x in rows[key].values()),(name,key))
        return rows

    for name,counts in (('短弧判空',chord),('正中心判空',expected)):
        data=read(name)
        tot=data.pop('total')
        require({k:r['processes'] for k,r in data.items()}==counts,name)
        require({k:sum(r[k] for r in data.values()) for k in tot}==tot,name)
        for r in data.values():
            require(r['empty']+2*r['ranges']==r['combinations'] and
                    r['strictLow']<=r['ranges'] and r['retry']<=r['combinations'] and
                    r['tried']>=r['retry']+r['combinations'],(name,r))
        if counts==chord:
            require(tot['ranges']==0,name)
        print(name,'empty',tot['empty'],'ranges',tot['ranges'],'proofs',tot['combinations'],flush=True)
    for name,counts in (('负中心角域',{'negative':1}),('正中心角域',expected)):
        data=read(name)
        require({k:r['processes'] for k,r in data.items()}==counts,name)
        for r in data.values():
            require(r['lines']+r['points']<=r['intersections'] and
                    r['dropLine']+r['dropPoint']<=r['drops'],(name,r))
        keys='intersections lines points drops dropLine dropPoint ranges quotients conflicts'.split()
        print(name,*(k+' '+str(sum(r[k] for r in data.values())) for k in keys),flush=True)

    # These tables are summaries, not self-contained impossibility proofs.
    # Compare the actual calls, including restarts, with the master trace.
    boundary=read('边界来源','group')
    all_probes=boundary.pop('total')
    require(set(boundary)=={'04','13','retry'},'boundary groups')
    require({k:sum(r[k] for r in boundary.values()) for k in all_probes}==all_probes,
            'boundary total')
    require({k:r['calls'] for k,r in boundary.items()}==calls,'boundary calls')
    require(probes=={'04':boundary['04']['probes'],
                     '13':boundary['13']['probes']+boundary['retry']['probes']},'boundary probes')
    for r in boundary.values():
        require(r['probes']>=r['rejected']>=r['mandatory']+2*r['axis']+3*r['triple']
                and r['empty']<=r['decisions']<=r['keys']
                and r['decisions']==r['axis']+r['triple']+r['mandatory']
                and r['forbidden']==r['angular']+r['supports']+r['turns']+r['mirrors']
                and r['forbidden']-r['angular']==r['loose']+r['tight']==r['always']+r['listed'],r)
    require((EVIDENCE/'边界错例.txt').read_text()=='boundary intentional faults rejected 8\n',
            'boundary fault control')

    groups={'负中心局部':{'negative':1},
            '正中心初筛局部':{k:n for k,n in expected.items() if k.startswith('base-')},
            '正中心续算局部':{k:n for k,n in expected.items() if not k.startswith('base-')}}
    for name,counts in groups.items():
        data=read(name,'group')
        tot=data.pop('total')
        require({k:r['processes'] for k,r in data.items()}==counts,name)
        require({k:(max if k=='maxnodes' else sum)(r[k] for r in data.values())
                 for k in tot}==tot,name)
        for r in data.values():
            require(r['queries']>=r['failed']>=max(r['strip']+r['folded'],r['rootX'])
                    and r['maxnodes']<=r['nodes']
                    and r['restarts']<=r['failed']+r['extra']+r['force']+r['conflict']+r['joint'],
                    (name,r))
            if name=='负中心局部':
                require(r['extra']==r['force']==r['conflict']==r['joint']==0,name)


def h3(exe):
    tree=(HERE/'h3tree.txt').read_bytes()
    out=sp.run([exe],input=tree,capture_output=True,check=True).stdout
    compare('三阶逐盒.txt',out)
    parts=tree.splitlines()[:5]
    require(parts[0]==b'B 0' and parts[1]==b'xy' and
            parts[3].startswith(b'xcy:0'), 'witness format')
    header=b'B 0\nxy\n'
    tests=[
        (b'B 1\n',b'wrong band'),
        (header+b'!',b'centroid'),
        (header+b':0',b'bad integer'),
        (header+b'C 0 0 0 1 13 0 1 -1',b'invalid path'),
        (header+b'C 0 0 0 1 23 0 1 -1',b'immediate return'),
        (header+b'C 0 0 0 1 0 0 1 -1',b'no Boolean contradiction'),
        (header+parts[2],b'unexpected end'),
        (header+parts[2]+b'\n:0',b'plane not strict'),
        (header+parts[2].replace(b' 262144 ',b' 8388608 ')+b'\nxcy:0',b'reference angle too far'),
        (header+parts[2]+b'\nxcy:1',b'bad integer'),
        (header+parts[2]+b'\nxcy:0?',b'unknown instruction'),
        (header+b'c'*25,b'invalid split'),
        (tree+b'!',b'trailing input'),
    ]
    for bad,reason in tests:
        p=sp.run([exe],input=bad,capture_output=True)
        require(p.returncode==1 and p.stderr.strip().endswith(reason),(p.returncode,p.stderr,reason))
    print('h3 intentional faults rejected',len(tests),flush=True)


def tree_faults(exe,name):
    if name=='ap_tree':
        b=b'G 9 1 0\nB 0\n'
        cases=[
            (b'G 9 3 0',b'inadmissible group'),
            (b'G 9 1 1',b'inadmissible group'),
            (b'G 9 1 0 B 2',b'wrong band'),
            (b+b'!',b'step too large'),
            (b'G 12 1 1 B 0 !',b'step bound'),
            (b+b':0',b'bad integer'),
            (b+b'F 0 0 0 1 37 0 1 -1',b'invalid path'),
            (b+b'F 0 0 0 1 275 0 1 -1',b'immediate return'),
            (b+b'F 0 0 0 1 0 0 0 1',b'tree has an assignment'),
            (b+b'A 0 0 1',b'missing vertex'),
            (b+b'A 0 0 0 1 1 1 9',b'bad contact edge'),
            (b+b'A 0 0 0 1 1 0 9',b'asymmetric contact possible'),
            (b+b'F 262144 8388480 0 6 0 0 1 -1 19 0 0 10 28 0 0 0 0 8 0 9 0 1 0 1 0 8 0 9 :0',
             b'plane not strict'),
        ]
    else:
        b=b'B 0 0\n'
        gate=b+b'G 32768 0 0 10 27 27 37 39 38 27 27 82 37 39\n'
        cases=[
            (b'B 2 0',b'bad integer'),
            (b+b'!',b'shape bound'),
            (b+b':0',b'bad integer'),
            (b'B 1 0 R 0 1',b'centroid sign or orientation'),
            (b+b'T 0 -1 0 0 1 0 0 1 -1',b'tree has a legal assignment'),
            (b+b'T 0 0 0 4194304 1',b'seed position'),
            (b+b'T 0 -1 0 0 1 23 0 1 -1',b'immediate return'),
            (b+b'G 0 0 0 10 0 0 0 0 0 0 0 0 0 100000',b'incomplete gate'),
            (b+b'G 0 0 0 10 0 0 0 0 0 100001 0 0 0 0',b'misplaced T'),
            (gate+b':0',b'non-strict plane'),
            (gate+b'~0',b'invalid refinement'),
            (gate+b'=0,0',b'jointly nonpositive pair'),
            (gate+b'=0,1',b'bad integer'),
        ]
    for sample,error in cases:
        p=sp.run([exe],input=sample,capture_output=True)
        require(p.returncode==1 and p.stderr.strip()==b'Rejected: '+error,
                (name,sample,p.returncode,p.stderr,error))
    print(name,'intentional faults rejected',len(cases),flush=True)


def differential(tmp,compiler):
    results=b''
    for source,option in [('local',[]),('local',['-DOUTER']),('offset',[]),('ap',[]),('vertices',[]),('h3',[]),('ap_tree',[]),('offset_tree',[])]:
        exe=tmp/(source+('-out' if option else ''))
        sp.run([compiler,'-std=c++17','-O2','-Wall','-Wextra','-ffp-contract=off',
                '-fsanitize=address,undefined','-fno-sanitize-recover=all',
                '-fno-omit-frame-pointer','-D_GLIBCXX_ASSERTIONS',*option,
                HERE/(source+'.cpp'),'-o',exe],check=True,cwd=ROOT)
        if source=='h3':
            h3(exe)
        elif source.endswith('_tree'):
            tree_faults(exe,source)
        elif source=='vertices':
            compare('顶点子集.txt',output([exe]))
        else:
            results+=output([exe])
    compare('离散比对.txt',results)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cpp',action='store_true',help='also run local differential tests')
    parser.add_argument('--cxx',default='c++')
    parser.add_argument('--quick',action='store_true',help='omit planar clipping, character and rank computations')
    args=parser.parse_args()
    with TemporaryDirectory(prefix='undecagon-review-') as t:
        temp=Path(t)
        compare('../五等分.log',output(PY+[HERE.parent/'audit.py']))
        compare('舍入界.txt',output(PY+[HERE/'bounds11.py']))
        compare('旋转区间.txt',output(PY+[HERE/'rotation11.py']))
        for wide,name in [(False,'near.txt'),(True,'统一邻域.txt')]:
            compare(name,output(PY+[NEAR/'check_near.py']+(['--uniform'] if wide else [])))
            mutations(temp,'uniform' if wide else 'near')
        compare('负中心逐面.txt',output(PY+[HERE/'check_negative.py']))
        mutations(temp,'negative')
        archive()
        compare('树形计数.txt',output(PY+[HERE/'trees.py']))
        observers()
        compare('续算核对.txt',output(PY+[HERE/'transfer.py']))
        if not args.quick:
            compare('平面复算.txt',output(PY+[HERE/'planar11.py']))
            compare('平面逐点比对.txt',output(PY+[HERE/'compare_planar.py']))
            compare('角度分类.txt',output(PY+[HERE/'characters11.py']))
            compare('逐块秩.txt',output(PY+[HERE/'rank11.py']))
            compare('逐块秩副本.txt',output(PY+[HERE/'rank11.py','--second']))
        if args.cpp:
            differential(temp,args.cxx)
    print('review checks passed', 'quick' if args.quick else 'full Python',
          'with C++' if args.cpp else 'without C++')


if __name__=='__main__':
    main()
