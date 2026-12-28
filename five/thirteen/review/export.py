"""Instrument the existing searches in a temporary directory, only for export."""
from pathlib import Path
import subprocess as sp
import sys

HERE = Path(__file__).resolve().parent
HERE11 = HERE.parents[1]/'review'
sys.path.insert(0, str(HERE11))
import ap_trace
import h3_trace
import offset_trace


def replace(s, a, b):
    if s.count(a) != 1:
        raise RuntimeError(('missing or ambiguous insertion', a))
    return s.replace(a, b)


def ap(work):
    source = ap_trace.patch()
    source = replace(source, 'if(k==0)fprintf(stream,"G ', 'fprintf(stream,"G ')
    (work/'ap_base.cpp').write_text(source)
    special = (HERE.parent/'ap13.cpp').read_text()
    special = replace(special, '../../oddsmall/verify_prime_ap.cpp', 'ap_base.cpp')
    special = replace(special, 'I tested=0', 'vector<array<int,5>> bad; I tested=0')
    special = replace(special, '++tested;', '++tested;bad.clear();')
    special = replace(special, '{a=-1;return false;}', '{bad.push_back({i,x,kind,k,l});a=-1;return false;}')
    special = replace(special, '++byCorner;', r'''
           fprintf(stream,"\nK %zu",bad.size());
           for(auto& u:bad)for(int a:u)fprintf(stream," %d",a);
           fputc('\n',stream);
           ++byCorner;''')
    special = replace(special, 'knownBox(b)){leaves++;return;', 'knownBox(b)){'+ap_trace.LEAF)
    special = replace(special, 'if(status==2){leaves++;return;', 'if(status==2){'+ap_trace.LEAF)
    special = replace(special, 'b.d[r]/=2;', '''fputc("cxyv"[r],stream);b.d[r]/=2;''')
    special = replace(special, '   z.visit2(', r'''
   z.stream=fopen("tree.txt","w");must(z.stream);
   fprintf(z.stream,"G %d 1 %d\nB %d\n",z.s.h,i,k);
   z.visit2(''')
    special = replace(special, 'printf("n=13 h=', 'must(!ferror(z.stream)&&fclose(z.stream)==0);printf("n=13 h=')
    special = replace(special, 'must(argc==2);', 'if(argc>2)return old_ap_main(argc,argv);must(argc==2);')
    # Give the renamed main an explicit successful return.
    source = replace(source, 'Cover(n,h,step,beta).run(i,m);', 'Cover(n,h,step,beta).run(i,m);return 0;')
    (work/'ap_base.cpp').write_text(source)
    (work/'write_ap.cpp').write_text(special)
    return [work/'write_ap.cpp']


def h3(work):
    exact = h3_trace.patch('exact.hpp', [('struct Cert{', 'struct Cert{ I number=-1;')])
    source = h3_trace.patch('verify.cpp', [
        ('    int n;', h3_trace.HOOK+'    int n;'),
        ('++made;++hits[d];', 'save(s.obs);++made;++hits[d];'),
        ('I high=0;Cert best;', 'I high=0;Cert best;vector<Obs> bestrows;'),
        ('if(lo>high)high=lo,', 'if(lo>high)bestrows=s.obs,high=lo,'),
        ('++made;++hits[level];', 'save(bestrows);++made;++hits[level];'),
        ('+3*b.d[0]){leaves++;', "+3*b.d[0]){fputc('!',proof);leaves++;"),
        ('explore(b,w)==2){leaves++;', r'''explore(b,w)==2){
           fprintf(proof,":%lld",(long long)known.front().number);
           if(leaves%80==79)fputc('\n',proof);
           leaves++;'''),
        ('b.d[r]/=2;', r'''fputc("cxyv"[r],proof);b.d[r]/=2;'''),
        ('visit({{0,0,0,', r'''proof=fopen("tree.txt","a");must(proof);
       fprintf(proof,"\nB %d\n",k);
       visit({{0,0,0,'''),
        ('printf("n=%d v=', 'must(!ferror(proof)&&fclose(proof)==0);printf("n=%d v=')])
    (work/'exact.hpp').write_text(exact)
    (work/'write_h3.cpp').write_text(source)
    return ['-I', h3_trace.SRC, work/'write_h3.cpp']


def offset(work):
    offset_trace.instrument(work)
    return [work/'cover.cpp']


def build(part, dest, options):
    work = dest/(part+'_src')
    work.mkdir()
    sources = {'ap': ap, 'h3': h3, 'offset': offset}[part](work)
    sp.run([*options, *sources, '-o', dest/(part+'_write')], check=True)

