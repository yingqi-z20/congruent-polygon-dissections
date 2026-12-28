"""Cross-check the per-band tables or recheck the optional tree archive.

Without arguments this only reads the compact metadata. For a full replay
use --replay with the separate ZIP file. The integer checkers read all
witnesses; neither the search code nor third-party Python modules are needed.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from csv import DictReader
from hashlib import sha256
from math import gcd
from pathlib import Path
import re
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile, ZIP_DEFLATED, ZipInfo

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
EVIDENCE=ROOT/'复核记录'/'十一边形'
LOG=EVIDENCE/'trees'
ARCHIVE=ROOT/'output'/'正十一边形五等分-分割树.zip'
CASES={'ap':[(h,s,b) for h in range(9,33,3) for b in [0,1] if b==0 or h%6==0
             for s in range(1,h) if 2*s<h and gcd(s,h)==1],
       'offset':[(b,k) for b in [0,1] for k in range(64)]}
PREFIX='undecagon-trees/'


def check(x,reason):
    if not x:
        raise ValueError(reason)


def read_hash(kind,platform):
    rows=(LOG/f'{kind}-{platform}.txt').read_text().splitlines()
    result={}
    for line in rows:
        h,p=line.split('  ')
        check(re.fullmatch('[0-9a-f]{64}',h) and p not in result,line)
        result[p]=h
    names=['-'.join(map(str,g))+'.txt' for g in CASES[kind]]
    check(list(result)==names,(kind,platform,'tree names'))
    return result


def records(kind):
    with (LOG/(kind+'.tsv')).open() as f:
        return [{k:int(v) for k,v in r.items()} for r in DictReader(f,delimiter='\t')]


def table(kind):
    rows=records(kind)
    original=(EVIDENCE/'asan'/(kind+'.txt')).read_text().splitlines()
    for r in rows:
        check(all(v>=0 for v in r.values()),r)
    if kind=='ap':
        check(len(rows)==len(original)==768,'AP count')
        cases=[(*g,k) for g in CASES[kind] for k in range(16)]
        for row,line,g in zip(rows,original,cases):
            h,s,b,k=g
            check([row[a] for a in ['h','step','beta','band']]==list(g),g)
            n=row['leaves']
            made=row['trees']+row['contacts']
            check(n==row['tree_cut']+row['vertex_cut']+row['step_cut'],g)
            check(not row['step_cut'] or s*11<h,g)
            check(row['used']<=made and row['obs']+10*row['inside']==row['planes'],g)
            check(row['path']<=8 and row['inside']<=row['obs'],g)
            check(line.startswith(f'n=11 h={h} step={s} beta={b} v={k}/16 boxes={n} certificates={made} '),g)
            check(int(line.split(' 0:')[1].split('/')[0])==row['contacts'],g)
        totals=['groups 48','bands 768']
        first=4
    else:
        check(2*len(rows)==len(original)==256,'sixfold count')
        for row,one,two,g in zip(rows,original[::2],original[1::2],CASES[kind]):
            b,k=g
            check((row['beta'],row['band'])==g,g)
            n=row['leaves']
            made=row['centers']+row['gates']+row['trees']
            dual=row['refined']+row['paired']
            check(n==row['shape']+row['single']+dual,g)
            check(row['used']<=made and row['path']<=9 and (not b or not row['centers']),g)
            check(one.startswith(f'n=11 beta={b} a={k}/64 leaves={n} made={made} unresolved=0 '),g)
            check(two.startswith(f'dual {dual} '),g)
        totals=['bands 128']
        first=2
    for key in list(rows[0])[first:]:
        op=max if key in ('depth','path') else sum
        totals.append(key+' '+str(op(row[key] for row in rows)))
    check((LOG/f'{kind}.txt').read_text().splitlines()==totals,(kind,'totals'))
    print(kind,'bands',len(rows),'leaves',sum(r['leaves'] for r in rows),
          'plane tests',sum(r['tests'] for r in rows),flush=True)


def differences():
    result=defaultdict(dict)
    with (LOG/'mirror.tsv').open() as f:
        for row in DictReader(f,delimiter='\t'):
            p=row['file']
            j=int(row['line'])
            a,b,c,d=[int(row[k]) for k in ['mac_k','mac_side','linux_k','linux_side']]
            check(p in ['9-1-0.txt','9-2-0.txt','9-4-0.txt'] and j>0 and j not in result[p],row)
            check(0<a<9 and 0<=b<11 and a+c==9 and b+d==10,row)
            result[p][j]=(f'0 0 1 0 {a} {b}\n'.encode(),f'0 0 1 0 {c} {d}\n'.encode())
    check({p:len(v) for p,v in result.items()}=={'9-1-0.txt':194,'9-2-0.txt':56,'9-4-0.txt':18},'mirror counts')
    return result


def offset_differences():
    result=defaultdict(lambda:defaultdict(dict))
    counts=Counter()
    with (LOG/'offset-mirror.tsv').open() as f:
        for r in DictReader(f,delimiter='\t'):
            p=r['file']
            line,index,a,b=[int(r[k]) for k in ('line','field','mac','linux')]
            check(line>0 and index>=5 and index not in result[p][line],r)
            result[p][line][index]=(a,b)
            counts[a,b]+=1
    check(counts=={(20,1):1133,(6,15):176,(50,59):1,(64,45):110,(95,14):4},counts)
    check(sum(len(d) for d in result.values())==1313,'gate count')
    return result


def mirror_gate(data,fields):
    # Only the two real seeds, p_0 and (p_5+p_6)/2, occur in the changes.
    words=data.split()
    check(words[0]==b'G' and (int(words[2]),int(words[3])) in ((0,0),(5,1<<21)),
          'gate not at a real seed')
    notes=list(map(int,words[5:]))
    check(len(notes)==int(words[4])>=10 and all(0<=n<88 for n in notes[:5]),'gate length')

    def skip(j,d=0):
        check(d<=10 and j<len(notes),'gate depth or index')
        if notes[j]==100001:
            check(d==0 and notes[j+1]==100002,'gate reversal')
            j+=1
        if notes[j]==100002:
            return skip(skip(j+1,d+1),d+1)
        if notes[j]==100000:
            check(j+2<len(notes) and all(0<=x<198 for x in notes[j+1:j+3]),'envelope')
            return j+3
        check(0<=notes[j]<88,'gate K')
        return j+1

    # A has five singleton notes. Find the five Z roots by parsing their
    # entire subtrees, so a child with coincidentally matching codes won't do.
    z=[]
    j=5
    for _ in range(5):
        z.append(j)
        j=skip(j)
    check(j==len(notes),'gate trailing data')
    for i,(a,b) in fields.items():
        k=i-5
        check(0<=k<len(notes) and notes[k]==a,'changed field')
        if a==95:
            # Second envelope at z=omega*(c-p); use z+eta^(-1)*e.
            # 95=(theta,r,l)=(2,2,7), 14=(0,1,3) on conjugate images.
            check(b==14 and k==z[3]+2 and notes[z[3]]==100000,'envelope mirror')
        else:
            # The fifth A or third Z root is real. T also preserves reality.
            check(k in (4,z[2]) and a//44==b//44 and a//11%4+b//11%4==1
                  and a%11+b%11==10,'K mirror')
        words[i]=str(b).encode()
    return b' '.join(words)+b'\n'


def metadata():
    tables={}
    ap,offset=differences(),offset_differences()
    for kind,edits in [('ap',ap),('offset',offset)]:
        table(kind)
        a=read_hash(kind,'Mac')
        b=read_hash(kind,'Linux')
        changed={p for p in a if a[p]!=b[p]}
        check(changed==set(edits),(kind,changed))
        for p in a:
            tables[PREFIX+kind+'/'+p]=(a[p],b[p],edits.get(p,{}))
    print('tree hashes',len(tables),'AP mirror lines',sum(map(len,ap.values())),
          'offset mirror lines',sum(map(len,offset.values())),
          'changed fields',sum(len(t) for d in offset.values() for t in d.values()),flush=True)
    return tables


def verify(data,entry,name,linux=False):
    a,b,edits=entry
    check(sha256(data).hexdigest()==a,(name,'archived tree'))
    if edits:
        lines=data.splitlines(keepends=True)
        for j,change in edits.items():
            check(1<j<=len(lines),(name,j))
            if name.startswith(PREFIX+'ap/'):
                x,y=change
                check(lines[j-1]==x and lines[j-2].startswith(b'A '),(name,j))
                lines[j-1]=y
            else:
                lines[j-1]=mirror_gate(lines[j-1],change)
        transformed=b''.join(lines)
        check(sha256(transformed).hexdigest()==b,(name,'Linux tree'))
        if linux:
            return transformed
    return data


def archive(path,tables,dest=None,linux=False):
    with ZipFile(path) as z:
        check(z.namelist()==list(tables),'file names or order')
        for p,entry in tables.items():
            check(z.getinfo(p).file_size<256*1024*1024,'file size')
            data=z.read(p)
            data=verify(data,entry,p,linux)
            if dest:
                target=dest/p[len(PREFIX):]
                target.parent.mkdir(parents=True,exist_ok=True)
                target.write_bytes(data)
    print('all exported streams verified against both manifests',flush=True)


def package(args,tables):
    inputs=dict(zip(CASES,args.pack))
    with TemporaryDirectory(dir=ARCHIVE.parent) as td:
        target=Path(td)/ARCHIVE.name
        digest=Path(str(target)+'.sha256')
        with ZipFile(target,'x') as z:
            for p,(mac,_,_) in tables.items():
                kind,file=p[len(PREFIX):].split('/')
                data=(inputs[kind]/file).read_bytes()
                check(sha256(data).hexdigest()==mac,p)
                info=ZipInfo(p,(2026,12,28,0,0,0))
                info.create_system=3
                info.external_attr=0o100644<<16
                z.writestr(info,data,compress_type=ZIP_DEFLATED,compresslevel=7)
        archive(target,tables)
        digest.write_text(sha256(target.read_bytes()).hexdigest()+'  '+target.name+'\n')
        target.replace(ARCHIVE)
        digest.replace(str(ARCHIVE)+'.sha256')
    print(ARCHIVE,ARCHIVE.stat().st_size,'bytes')


def replay(args,tables):
    with TemporaryDirectory() as td:
        work=Path(td)
        archive(args.replay,tables,work,args.linux)
        platform='Linux' if args.linux else 'Mac'
        print('checking archived proposals from',platform,flush=True)
        for kind in CASES:
            out=work/(kind+'-result')
            cmd=[sys.executable,'-I','-S','-B',HERE/(kind+'_trace.py'),
                 '--read-dir',work/kind,'--jobs',str(args.jobs),'--out',out,'--cxx',args.cxx]
            if args.asan:
                cmd.append('--asan')
            sp.run(cmd,check=True)
            for filename,logname in [('bands.tsv',kind+'.tsv'),('summary.txt',kind+'.txt'),
                                     ('trees.sha256',kind+'-'+platform+'.txt')]:
                check((out/filename).read_bytes()==(LOG/logname).read_bytes(),(kind,filename))
    print('all integer tree checks passed')


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    mode=p.add_mutually_exclusive_group()
    mode.add_argument('--pack',type=Path,nargs=2,metavar=('AP_DIR','OFFSET_DIR'))
    mode.add_argument('--verify',type=Path,metavar='ZIP')
    mode.add_argument('--replay',type=Path,metavar='ZIP')
    p.add_argument('--cxx',default='c++')
    p.add_argument('--jobs',default=1,type=int)
    p.add_argument('--asan',action='store_true')
    p.add_argument('--linux',action='store_true',help='replay the reconstructed Linux proposals')
    args=p.parse_args()
    check(args.jobs>0,'nonpositive job count')
    check(not args.linux or args.replay,'--linux requires --replay')
    tables=metadata()
    if args.pack:
        package(args,tables)
    elif args.verify:
        archive(args.verify,tables)
    elif args.replay:
        replay(args,tables)
