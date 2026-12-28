"""Export the entire n=11 ternary-cluster cover from a temporary build.

Only the exporter needs the original search code. The second checker h3.cpp
expects an uncompressed ASCII stream and links no part of that code.
"""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import subprocess as sp

HERE=Path(__file__).resolve().parent
SRC=HERE.parent/'h3'
EVIDENCE=HERE.parents[1]/'复核记录'/'十一边形'

HOOK=r'''
    FILE* proof=nullptr;
    void save(const vector<Obs>& rows){
       Cert& w=known.front();
       w.number=made;
       fprintf(proof,"\nC %lld %lld %lld %zu",(long long)w.seed.x,
               (long long)w.seed.y,(long long)w.angle,rows.size());
       for(auto a:rows)
           fprintf(proof," %llu %d %d %d",(unsigned long long)a.id,
                   a.k,a.need,a.need?-1:a.plane);
       fputc('\n',proof);
    }
'''


def patch(name,changes):
    s=(SRC/name).read_text()
    for a,b in changes:
        if s.count(a)!=1:
            raise ValueError((name,a))
        s=s.replace(a,b)
    return s


def export(out,cxx):
    exact=patch('exact.hpp',[('struct Cert{','struct Cert{ I number=-1;')])
    source=patch('verify.cpp',[
       ('    int n;',HOOK+'    int n;'),
       ('++made;++hits[d];','save(s.obs);++made;++hits[d];'),
       ('I high=0;Cert best;', 'I high=0;Cert best;vector<Obs> bestrows;'),
       ('if(lo>high)high=lo,','if(lo>high)bestrows=s.obs,high=lo,'),
       ('++made;++hits[level];','save(bestrows);++made;++hits[level];'),
       ('+3*b.d[0]){leaves++;',"""+3*b.d[0]){fputc('!',proof);leaves++;"""),
       ('explore(b,w)==2){leaves++;',r'''explore(b,w)==2){
           fprintf(proof,":%lld",(long long)known.front().number);
           if(leaves%80==79)fputc('\n',proof);
           leaves++;'''),
       ('b.d[r]/=2;',r'''fputc("cxyv"[r],proof);
       b.d[r]/=2;'''),
       ('visit({{0,0,0,',r'''proof=fopen("h3tree.txt","a");must(proof);
       fprintf(proof,"\nB %d\n",k);
       visit({{0,0,0,'''),
       ('printf("n=%d v=',r'''must(!ferror(proof)&&fclose(proof)==0);
       printf("n=%d v=''')])
    with TemporaryDirectory(prefix='h3trace-') as tmp:
        work=Path(tmp)
        (work/'exact.hpp').write_text(exact)
        (work/'trace.cpp').write_text(source)
        sp.run([cxx,'-std=c++17','-O3','-ffp-contract=off','-Wall','-Wextra',
                '-fsanitize=undefined,address','-fno-sanitize-recover=all',
                '-D_GLIBCXX_ASSERTIONS','-I',SRC,'trace.cpp','-o','trace'],
                cwd=work,check=True)
        p=sp.run([work/'trace','11','16'],cwd=work,check=True,stdout=sp.PIPE)
        clean=lambda b:re.sub(rb'cpu \d+\.\d+',b'cpu -',b)
        if clean(p.stdout)!=clean((EVIDENCE/'asan'/'h3.txt').read_bytes()):
            raise ValueError('search counts changed')
        trace=(work/'h3tree.txt').read_bytes().strip()+b'\n'
        if out:
            with out.open('xb') as f:
                f.write(trace)
        elif trace!=(HERE/'h3tree.txt').read_bytes():
            raise ValueError('different witness stream, check it separately')
        print('h3 complete search counts agree, witness bytes',len(trace))


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--cxx',default='c++')
    parser.add_argument('--save',type=Path)
    args=parser.parse_args()
    export(args.save,args.cxx)
