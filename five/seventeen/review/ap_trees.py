"""Independently verify selected AP trees, including all repartitioned bands.

Adapt the order-13 tree reader to order 17. Cover.cpp is used only to
export the split axes, observation lists and references to those lists.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess as sp
from tempfile import TemporaryDirectory
from h3 import BASE,HERE,export
from progressions import EXTRA

replace = export.replace


def resize(source,changes):
    return re.sub(r'\b\d+\b',lambda t:str(changes.get(int(t[0]),t[0])),source)


def build(work,cxx):
    src = export.ap_trace.patch()
    src = replace(src,'if(k==0)fprintf(stream,"G ','fprintf(stream,"G ')
    src = replace(src,'Cover(n,h,step,beta).run(i,m);','Cover(n,h,step,beta).run(i,m);return 0;')
    (work/'base.cpp').write_text(src)
    s = (HERE.parent/'ap17.cpp').read_text()
    for old,new in [
        ('../../oddsmall/verify_prime_ap.cpp','base.cpp'),
        ('I tested=0','vector<array<int,5>> bad; I tested=0'),
        ('++tested;', '++tested;bad.clear();'),
        ('{a=-1;return false;}','{bad.push_back({i,x,kind,k,l});a=-1;return false;}'),
        ('++byCorner;',r'''fprintf(stream,"\nK %zu",bad.size());
             for(auto& u:bad)for(int a:u)fprintf(stream," %d",a);
             fputc('\n',stream);++byCorner;'''),
        ('<low){++leaves;',"""<low){fputc('!',stream);++leaves;"""),
        ('knownBox(b)){leaves++;return;','knownBox(b)){'+export.ap_trace.LEAF),
        ('if(status==2){leaves++;return;','if(status==2){'+export.ap_trace.LEAF),
        ('b.d[r]/=2;',r'''fputc("cxyv"[r],stream);b.d[r]/=2;'''),
        ('if(h>18)','if(h>18 && !(k==0 && ((h==27&&step==4&&!beta)||(h==30&&step==7&&beta)||(h==42&&step==5&&beta))))'),
        ('   z.visit2(',r'''   z.stream=fopen("tree.txt","w");must(z.stream);
   fprintf(z.stream,"G %d %d %d\nB %d\n",h,step,beta,k);
   z.visit2('''),
        ('printf("n=17 h=', 'must(!ferror(z.stream)&&fclose(z.stream)==0);printf("n=17 h=')]:
        s=replace(s,old,new)
    (work/'search.cpp').write_text(s)
    # The regular h-gon carried by any asymmetric Y pattern cannot
    # have a vertex at the polygon corner once h>17. For symmetric
    # patterns both covering summands must be at the same site.
    t=(BASE/'tangents.hpp').read_text()
    t=replace(t,'h==9||h==12','9<=h&&h<=48&&h%3==0')
    t=replace(t,'j<=6','j<=8')
    t=replace(t,'Masks y=masks[0][j];','if(h>17 && k!=m)continue; Masks y=masks[0][j];')
    (work/'tangents.hpp').write_text(resize(t,{12:16,13:17,14:18,24:32,26:34}))
    f=(BASE/'fourbox.hpp').read_text().replace('../../review/trig.hpp','trig.hpp')
    (work/'fourbox.hpp').write_text(resize(f,{13:17,26:34,52:68}))
    a=(BASE/'ap.cpp').read_text()
    a=replace(a,'t?13:7','t?17:9')
    (work/'verify.cpp').write_text(resize(a,{13:17,12:16,26:34,36:48}))
    options=[cxx,'-std=c++17','-O3','-ffp-contract=off','-I',HERE.parents[1]/'review']
    sp.run([*options,work/'search.cpp','-o',work/'export'],check=True)
    sp.run([*options,'-fsanitize=undefined','-fno-sanitize-recover=all',
            work/'verify.cpp','-o',work/'check'],check=True)


def run():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--jobs',type=int,default=2)
    parser.add_argument('--cxx',default='c++')
    args=parser.parse_args()
    cases=sorted(EXTRA)+[(9,1,0,3),(12,1,1,14),(15,7,0,11),(18,5,0,1),
                         (18,7,1,0),(21,1,0,2),(48,23,1,15)]
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        build(work,args.cxx)
        def verify(key):
            with TemporaryDirectory(dir=work) as folder:
                log=sp.check_output([work/'export',*map(str,key)],cwd=folder,text=True)
                with (Path(folder)/'tree.txt').open('rb') as stream:
                    out=sp.check_output([work/'check'],stdin=stream,text=True)
                h,s,b,k,n,step,tree,vertex,trees,vertices,used,obs,inside,planes,tests,depth,path,corners,cells=map(int,out.split())
                prefix=f'n=17 h={h} step={s} beta={b} v={k}/16 boxes={n} certificates={trees+vertices+corners} '
                if (h,s,b,k)!=key or not log.startswith(prefix) or step+tree+vertex+corners!=n:
                    raise ValueError(key,log,out)
                return [h,s,b,k,n,step,tree,vertex,corners,cells,obs,tests]
        print('h step beta k boxes byStep byTree byVertex byCorner cells observations strict_tests',flush=True)
        with ThreadPoolExecutor(args.jobs) as pool:
            for row in pool.map(verify,cases):
                print(*row,flush=True)
        print('verified',len(cases),'bands')


if __name__=='__main__':
    run()
