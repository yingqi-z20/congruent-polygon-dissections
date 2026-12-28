"""Short demonstration. Check two whole AP bands and the final 35 mixed inputs.

The latter are read from the archive. This cannot replace computing stages
0 through 6, checking the other 1118 bands or the mathematical reduction.
"""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import subprocess as sp
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
SRC=HERE.parent
DATA=HERE.parents[2]/'复核记录'/'十三边形'/'mixed'


def need(ok,*context):
    if not ok:
        raise ValueError(*context)


def run(exe,*args,text=None):
    proc=sp.run([exe,*map(str,args)],input=text,text=True,capture_output=True,check=True)
    need(not proc.stderr,proc.stderr[:2000])
    return proc.stdout.strip()


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('--cxx',default='c++')
    p.add_argument('--asan',action='store_true')
    args=p.parse_args()
    flags=[args.cxx,'-O3','-std=c++17','-ffp-contract=off','-D_GLIBCXX_ASSERTIONS',
           '-fsanitize=address,undefined' if args.asan else '-fsanitize=undefined',
           '-fno-sanitize-recover=all']
    with TemporaryDirectory() as tmp:
        ap,sw=Path(tmp)/'ap',Path(tmp)/'sweep'
        for name,exe in [('ap13',ap),('sweep',sw)]:
            sp.run([*flags,SRC/(name+'.cpp'),'-o',exe],check=True)
        for b,(h,k) in enumerate(((9,3),(12,14))):
            s=run(ap,b)
            m=re.fullmatch(rf'n=13 h={h} step=1 beta={b} v={k}/16 boxes=(\d+) certificates=\d+ .* 10:(\d+)/(\d+)',s)
            need(m and 0<int(m[1]) and int(m[2])<=min(int(m[1]),int(m[3])),s)
            print(s,flush=True)
        tilt=run(sw,'tilt')
        need(re.fullmatch(r'tilt cells 292 peak \d+',tilt),tilt)
        print(tilt)
        raw=(DATA/'stage6.txt').read_bytes()
        expected=(DATA/'summary.txt').read_text().splitlines()[7].split()
        need(expected[:2]==['6','512'] and expected[-1]==sha256(raw).hexdigest(),'input hash')
        counts=Counter()
        probes=over=trials=0
        for line in raw.decode('ascii').splitlines():
            j,d,idx,body=line.split(' ',3)
            need(j=='0' and d=='5' and idx in ('0','1') and body.startswith('open '),line)
            counts[idx]+=1
            s=run(sw,j,d,1024,6,8,180,700,idx,0,14,'resume',text=body+'\n')
            m=re.fullmatch(rf'scan 0 5 idx {idx} forms 1 jobs 1 domains \d+ trials (\d+) nodes \d+ '
                           r'probes (\d+) over (\d+) open 0 cpu [0-9.e+-]+',s)
            need(m,line,s)
            trials+=int(m[1])
            probes+=int(m[2])
            over+=int(m[3])
        need(counts=={'0':16,'1':19},counts)
        print('stage 7 inputs',sum(counts.values()),'split',counts['0'],counts['1'],
              'trials',trials,'probes',probes,'over',over,'open 0')
        print('Sample only. Earlier mixed stages and other bands need separate replay.')


if __name__=='__main__':
    main()

