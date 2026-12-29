"""Generate the threefold trees from scratch. Replay with a separate verifier."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
BASE=HERE.parents[1]/'thirteen/review'
sys.path.insert(0,str(BASE))
import export


def run():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs',type=int,default=2)
    parser.add_argument('--cxx',default='c++')
    args=parser.parse_args()
    with TemporaryDirectory() as folder:
        work=Path(folder)
        options=[args.cxx,'-std=c++17','-O3','-ffp-contract=off']
        export.build('h3',work,options)
        # The 12 maps and the indices 12..14 in a state have no relation
        # to the polygon size. Change only the phase scale and side indices.
        frame=(BASE/'fourbox.hpp').read_text()
        frame=frame.replace('../../review/trig.hpp','trig.hpp')
        frame=re.sub(r'\b(13|26|52)\b',lambda t: str(int(t[0])//13*17),frame)
        check=(BASE/'h3.cpp').read_text().replace('n=13','n=17')
        if check.count('read(0,12)')!=1 or check.count('j<13')!=1:
            raise ValueError('unexpected verifier')
        check=check.replace('read(0,12)','read(0,16)').replace('j<13','j<17')
        (work/'fourbox.hpp').write_text(frame)
        (work/'check.cpp').write_text(check)
        sp.run([*options,'-I',HERE.parents[1]/'review','-fsanitize=undefined',
                '-fno-sanitize-recover=all',work/'check.cpp','-o',work/'check'],check=True)
        def band(k):
            wd=work/str(k)
            wd.mkdir()
            s=sp.check_output([work/'h3_write','17','16',str(k)],cwd=wd,text=True)
            m=re.match(rf'n=17 v={k}/16 boxes (\d+) +certificates (\d+) +cpu ',s)
            if not m:
                raise ValueError(k,s)
            return tuple(map(int,m.groups()))

        with ThreadPoolExecutor(args.jobs) as pool, (work/'trees').open('wb') as dest:
            expected=[]
            for k,totals in enumerate(pool.map(band,range(16))):
                expected.append(totals)
                with (work/str(k)/'tree.txt').open('rb') as tree:
                    shutil.copyfileobj(tree,dest)
        with (work/'trees').open('rb') as stream:
            result=sp.check_output([work/'check'],stdin=stream,text=True)
        archive=(HERE.parents[2]/'复核记录/十七边形/fixed/h3.txt').read_text().splitlines()
        for k,(n,t) in enumerate(expected):
            if (not re.fullmatch(rf'band {k} leaves {n} centroid \d+ lists {t} used \d+',result.splitlines()[k])
                    or not re.match(rf'n=17 v={k}/16 boxes {n} +certificates {t} +cpu ',archive[2*k])):
                raise ValueError(k,n,t)
        print(result,end='')


if __name__=='__main__':
    run()
