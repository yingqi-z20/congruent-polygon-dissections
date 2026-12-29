"""Rediscover the rotation tables from the two continuous parameter charts."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess as sp


def main():
    root=Path(__file__).resolve().parent
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--jobs',type=int,default=1)
    parser.add_argument('--cxx',default=os.environ.get('CXX','c++'))
    args=parser.parse_args()
    work=args.out.resolve()
    raw=work/'parts'
    work.mkdir(parents=True,exist_ok=False)
    raw.mkdir()
    for name in ['make','refine','cuts','verify','verify_small']:
        flags=['-fsanitize=undefined','-fno-sanitize-recover=all'] if name.startswith('verify') else []
        sp.run([args.cxx,'-O3','-std=c++17','-Wall','-Wextra',*flags,root/(name+'.cpp'),'-o',work/name],check=True)

    def one(group):
        mode,kind,a=group
        f=raw/f'{mode}-{kind}-{a:03d}.txt'
        with f.open('xb') as out, f.with_suffix('.log').open('xb') as err:
            sp.run([work/'make','401',str(kind),str(mode),str(a),str(a+10)],stdout=out,stderr=err,check=True)
        return f

    groups=[(k,t,i) for k in [0,1] for t in [2,4] for i in range(0,360,10)]
    big=work/'大边数.txt'
    small=work/'小边数.txt'
    with ThreadPoolExecutor(args.jobs) as pool, big.open('xb') as out:
        for f in pool.map(one,groups):
            out.write(f.read_bytes())
    for exe,outfile in [('verify',work/'大边数.log'),('cuts',work/'下界.txt'),('refine',small)]:
        with big.open('rb') as base, outfile.open('xb') as out:
            sp.run([work/exe],stdin=base,stdout=out,check=True)
    with (work/'小边数.log').open('xb') as out:
        sp.run([work/'verify_small',big,small],stdout=out,stderr=sp.STDOUT,check=True)
    print((work/'大边数.log').read_text(),(work/'小边数.log').read_text(),sep='')


if __name__=='__main__':
    main()
