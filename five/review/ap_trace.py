"""Regenerate the 48 x 16 Theorem 35 trees and verify them independently.

One file per group. By default the files live only until verification. --keep
retains the files in OUT/trees for a subsequent run with --read-dir OUT/trees.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from math import gcd
from pathlib import Path
import subprocess as sp
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
SRC=ROOT/'oddsmall'/'verify_prime_ap.cpp'
LOG=ROOT/'复核记录'/'十一边形'
GROUPS=[(h,s,b) for h in range(9,33,3) for b in range(1+(h%6==0))
        for s in range(1,(h+1)//2) if gcd(s,h)==1]
HEADER='h step beta band leaves step_cut tree_cut vertex_cut trees contacts used obs inside planes tests depth path'
ORDINARY=r'''
       auto &z=known.front();
       z.number=made;
       fprintf(stream,"\nF %lld %lld %lld %zu",(long long)z.angle,
               (long long)z.seed.x,(long long)z.seed.y,s.obs.size());
       for(auto a:s.obs)
           fprintf(stream," %llu %d %d %d",(unsigned long long)a.id,
                   a.k,a.need,a.need?-1:a.plane);
       fputc('\n',stream);
'''
CONTACT=r'''
        auto &w=known.front();
        w.number=made;
        fprintf(stream,"\nA %lld\n",(long long)w.angle);
        size_t nrows=0;
        for(int t=int(s.h>n);t<=1;t++)for(int j=0;j<(t?n:(n+1)/2);j++){
            const auto &v=notes.at(nrows++);
            fprintf(stream,"%d %d %zu",t,j,v.size());
            for(auto a:v){
                must(!a.need);
                fprintf(stream," %llu %d %d",(unsigned long long)a.id,a.k,a.plane);
            }
            fputc('\n',stream);
        }
        must(nrows==notes.size());
'''
OPEN=r'''
       stream=fopen("tree.txt","a");
       must(stream);
       if(k==0)fprintf(stream,"G %d %d %d\n",s.h,s.step,s.beta);
       fprintf(stream,"\nB %d\n",k);
'''
LEAF=r'''fprintf(stream,":%lld",(long long)known.front().number);
          if(leaves%80==79)fputc('\n',stream);
          leaves++;return;'''


def require(test,detail):
    if not test:
        raise RuntimeError(detail)


def patch():
    source=SRC.read_text()
    for a,b in [
        ('struct Cert{','struct Cert{ I number=-1;'),
        ('struct Cover{','struct Cover{ FILE *stream=nullptr;'),
        ('++made;++hits[d];',ORDINARY+'       ++made;++hits[d];'),
        ('k.angle=b.m[3];','k.angle=b.m[3]; vector<vector<Obs>> notes;'),
        ('must(!needed);','must(!needed); notes.push_back(s.obs);'),
        ('++made;++hits[0];',CONTACT+'        ++made;++hits[0];'),
        ('<low){++leaves;',"""<low){fputc('!',stream);++leaves;"""),
        ('knownBox(b)){leaves++;return;', 'knownBox(b)){'+LEAF),
        ('if(status==2){leaves++;return;', 'if(status==2){'+LEAF),
        ('b.d[r]/=2;',r'''fputc("cxyv"[r],stream); b.d[r]/=2;'''),
        ('visit({{0,0,0,',OPEN+'       visit({{0,0,0,'),
        ('printf("n=%d h=','must(!ferror(stream)&&fclose(stream)==0);printf("n=%d h=')]:
        require(source.count(a)==1,a)
        source=source.replace(a,b)
    return source


def file_hash(p):
    s=sha256()
    with p.open('rb') as stream:
        for b in iter(lambda:stream.read(2**20),b''):
            s.update(b)
    return s.hexdigest()


def run(g,args,build):
    name='-'.join(map(str,g))+'.txt'
    with TemporaryDirectory(dir=build) as wd:
        work=Path(wd)
        original=''
        if args.read_dir:
            tree=args.read_dir/name
        else:
            p=sp.run([build/'trace','11',*map(str,g)],check=True,cwd=work,
                     stdout=sp.PIPE,text=True)
            original=p.stdout
            tree=work/'tree.txt'
        with tree.open('rb') as stream:
            p=sp.run([build/'check'],check=True,stdin=stream,stdout=sp.PIPE,text=True)
        rows=[tuple(map(int,r.split())) for r in p.stdout.splitlines()]
        require(len(rows)==17 and rows[0]==g,g)
        data=[]
        for i,line in enumerate(rows[1:]):
            require(line[0]==i and len(line)==14 and line[1]==sum(line[2:5]),(g,line))
            if original:
                h,s,b=g
                expected=f'n=11 h={h} step={s} beta={b} v={i}/16 boxes={line[1]} certificates={sum(line[5:7])} '
                require(original.splitlines()[i].startswith(expected),(expected,original.splitlines()[i]))
            data.append(g+line)
        if original:
            require(len(original.splitlines())==16,'unrecognized search log')
        digest=file_hash(tree)+'  '+name
        if args.keep:
            tree.replace(args.out/'trees'/name)
        print('checked',*g,'bands 16 leaves',sum(row[4] for row in data),flush=True)
        return data,digest,original


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--jobs',type=int,default=1)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--cxx',default='c++')
    p.add_argument('--group',nargs=3,type=int,metavar=('H','STEP','BETA'))
    p.add_argument('--asan',action='store_true')
    g=p.add_mutually_exclusive_group()
    g.add_argument('--keep',action='store_true')
    g.add_argument('--read-dir',type=Path)
    args=p.parse_args()
    require(len(set(GROUPS))==len(GROUPS)==48,'group generation')
    cases=[tuple(args.group)] if args.group else GROUPS
    require(args.jobs>0 and set(cases)<=set(GROUPS),'check jobs and group')
    args.out=args.out.resolve()
    args.out.mkdir(parents=True,exist_ok=False)
    if args.keep:
        (args.out/'trees').mkdir()
    options=[args.cxx,'-std=c++17','-O3','-ffp-contract=off','-Wall','-Wextra',
             '-D_GLIBCXX_ASSERTIONS','-fno-sanitize-recover=all',
             '-fsanitize=address,undefined' if args.asan else '-fsanitize=undefined']
    with TemporaryDirectory(dir=args.out) as tmp:
        build=Path(tmp)
        sp.run(options+[HERE/'ap_tree.cpp','-o',build/'check'],check=True)
        if not args.read_dir:
            (build/'trace.cpp').write_text(patch())
            sp.run(options+[build/'trace.cpp','-o',build/'trace'],check=True)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            results=list(pool.map(lambda g:run(g,args,build),cases))
    data=[line for group,_,_ in results for line in group]
    keys=HEADER.split()
    totals=[sum if k not in ('depth','path') else max for k in keys]
    require(len(data)==16*len(cases),'number of bands')
    columns=['groups '+str(len(cases)),'bands '+str(len(data))]
    for j in range(4,len(keys)):
        columns.append(keys[j]+' '+str(totals[j](r[j] for r in data)))
    summary='\n'.join(columns)+'\n'
    files={'bands.tsv':'\t'.join(keys)+'\n'+''.join('\t'.join(map(str,r))+'\n' for r in data),
           'trees.sha256':''.join(digest+'\n' for _,digest,_ in results),
           'summary.txt':summary}
    if not args.read_dir:
        search=''.join(log for _,_,log in results)
        if not args.group:
            print('same search counts as recorded:',search==(LOG/'asan'/'ap.txt').read_text())
        files['search.txt']=search
    for name,content in files.items():
        (args.out/name).write_text(content,encoding='ascii')
    print(summary,end='')


if __name__=='__main__':
    main()
