"""Export and independently check the n=11 sixfold branch, one file per band.

--keep retains all exported files in OUT/trees. --read-dir OUT/trees can then
run the integer verifier without compiling or calling the search code.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import re
import subprocess as sp
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
SRC=HERE.parent/'offset'
LOG=ROOT/'复核记录'/'十一边形'
CASES=[(b,k) for b in range(2) for k in range(64)]
HEADER='beta band leaves shape single refined paired used centers gates trees obs gate_pairs envelopes planes tests ratios depth path'
TREE=r'''
       pr.text="T "+to_string(t.a)+" "+to_string(h.k)+" "+to_string(h.frac)
               +" "+to_string(h.len)+" "+to_string(obs.size());
       for(auto z:obs)
           pr.text+=" "+to_string(z.w)+" "+to_string(z.k)+" "+to_string(z.p)
                  +" "+to_string(z.p?-1:z.l);
'''
GATE=r'''
       a.text="G "+to_string(t.a)+" "+to_string(h.k)+" "+to_string(h.frac)
             +" "+to_string(rule.size());
       for(int q:rule)a.text+=" "+to_string(q);
'''
ADD=r'''
     ck(!z.text.empty());
     z.number=hit;
     fprintf(proof,"\n%s\n",z.text.c_str());
'''
ONE=r'''fprintf(proof,":%lld",(long long)recent.front().number);
      if(leaves%80==79)fputc('\n',proof);
      leaves++;return;'''


def require(test,detail):
    if not test:
        raise RuntimeError(detail)


def patch(build,name,edits):
    s=(SRC/name).read_text()
    for a,b in edits:
        require(s.count(a)==1,(name,a))
        s=s.replace(a,b)
    (build/name).write_text(s)


def instrument(build):
    patch(build,'plane.hpp',[
        ('#include <vector>','#include <string>\n#include <vector>'),
        ('struct Cert{','struct Cert{ I number=-1; string text;')])
    patch(build,'gate.hpp',[('return std::move(a);',GATE+'       return std::move(a);')])
    patch(build,'tree.hpp',[('return pr;',TREE+'       return pr;')])
    patch(build,'mesh.hpp',[])
    patch(build,'cover.cpp',[
        ('struct Solver{','struct Solver{ FILE *proof=nullptr;'),
        ('recent.push_front(std::move(z));',ADD+'     recent.push_front(std::move(z));'),
        ('z.a=b.m[4];','z.a=b.m[4];z.text="R "+to_string(z.a)+" "+to_string(j>0?1:-1);'),
        ('Few cand[6];','I ids[6]{};Few cand[6];'),
        ('if(cand[m].cnt==0)return true;',r'''ids[m]=recent[j].number;
            if(cand[m].cnt==0){fprintf(proof,"~%lld",(long long)ids[m]);return true;}'''),
        ('if(cand[m].impossible(cand[k]))return true;',
         r'''if(cand[m].impossible(cand[k])){
                fprintf(proof,"=%lld,%lld",(long long)ids[m],(long long)ids[k]);return true;
            }'''),
        ('+b.r[3]){leaves++;',"""+b.r[3]){fputc('!',proof);leaves++;"""),
        ('if(recentFits(b)){leaves++;return;','if(recentFits(b)){'+ONE),
        ('if(s==2){leaves++;return;','if(s==2){'+ONE),
        ('if(search(b,b,w,true)==2){leaves++;return;','if(search(b,b,w,true)==2){'+ONE),
        ('if(spatial(b,b,w,true)==2){leaves++;return;','if(spatial(b,b,w,true)==2){'+ONE),
        ('b.r[h]/=2;',r'''fputc("cxyet"[h],proof); b.r[h]/=2;'''),
        ('go({{0,0,0,0,',r'''proof=fopen("tree.txt","w");ck(proof);
   fprintf(proof,"B %d %d\n",beta,k);
   go({{0,0,0,0,'''),
        ('printf("n=%d beta=','ck(!ferror(proof)&&fclose(proof)==0);printf("n=%d beta=')])


def run(g,args,build):
    b,k=g
    name=f'{b}-{k}.txt'
    with TemporaryDirectory(dir=build) as wd:
        work=Path(wd)
        original=''
        if args.read_dir:
            tree=args.read_dir/name
        else:
            p=sp.run([build/'trace','11',str(b),'64',str(k),str(k+1)],cwd=work,
                     check=True,stdout=sp.PIPE,text=True)
            tree=work/'tree.txt'
            original=p.stdout
        with tree.open('rb') as stream:
            p=sp.run([build/'check'],check=True,stdin=stream,stdout=sp.PIPE,text=True)
        row=tuple(map(int,p.stdout.split()))
        require(len(row)==len(HEADER.split()) and row[:2]==g and row[2]==sum(row[3:7]),(g,row))
        if original:
            lines=original.splitlines()
            expected=f'n=11 beta={b} a={k}/64 leaves={row[2]} made={sum(row[8:11])} unresolved=0 '
            require(len(lines)==2 and lines[0].startswith(expected)
                    and lines[1].startswith(f'dual {row[5]+row[6]} '),original)
        s=sha256()
        with tree.open('rb') as stream:
            for part in iter(lambda:stream.read(2**20),b''):
                s.update(part)
        digest=s.hexdigest()+'  '+name
        if args.keep:
            tree.replace(args.out/'trees'/name)
        print('checked',*g,'leaves',row[2],flush=True)
        return row,digest,original


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--jobs',type=int,default=1)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--cxx',default='c++')
    p.add_argument('--band',nargs=2,type=int,metavar=('BETA','K'))
    p.add_argument('--asan',action='store_true')
    g=p.add_mutually_exclusive_group()
    g.add_argument('--keep',action='store_true')
    g.add_argument('--read-dir',type=Path)
    args=p.parse_args()
    cases=[tuple(args.band)] if args.band else CASES
    require(args.jobs>0 and set(cases)<=set(CASES),'check jobs and band')
    args.out=args.out.resolve()
    args.out.mkdir(parents=True,exist_ok=False)
    if args.keep:
        (args.out/'trees').mkdir()
    options=[args.cxx,'-std=c++17','-O3','-ffp-contract=off','-Wall','-Wextra',
             '-D_GLIBCXX_ASSERTIONS','-fno-sanitize-recover=all',
             '-fsanitize=address,undefined' if args.asan else '-fsanitize=undefined']
    with TemporaryDirectory(dir=args.out) as tmp:
        build=Path(tmp)
        sp.run(options+[HERE/'offset_tree.cpp','-o',build/'check'],check=True)
        if not args.read_dir:
            instrument(build)
            sp.run(options+[build/'cover.cpp','-o',build/'trace'],check=True)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            results=list(pool.map(lambda g:run(g,args,build),cases))
    data=[row for row,_,_ in results]
    require([r[:2] for r in data]==cases,'coverage')
    keys=HEADER.split()
    columns=['bands '+str(len(data))]
    for j in range(2,len(keys)):
        aggregate=max if keys[j] in ('depth','path') else sum
        columns.append(keys[j]+' '+str(aggregate(r[j] for r in data)))
    summary='\n'.join(columns)+'\n'
    files={'bands.tsv':'\t'.join(keys)+'\n'+''.join('\t'.join(map(str,r))+'\n' for r in data),
           'trees.sha256':''.join(digest+'\n' for _,digest,_ in results),
           'summary.txt':summary}
    if not args.read_dir:
        search=''.join(log for _,_,log in results)
        if not args.band:
            def norm(s):
                return re.sub(r'cpu [0-9.]+','cpu -',s)
            print('same search counts as recorded:',norm(search)==norm((LOG/'asan'/'offset.txt').read_text()))
        files['search.txt']=search
    for name,content in files.items():
        (args.out/name).write_text(content,encoding='ascii')
    print(summary,end='')


if __name__=='__main__':
    main()
