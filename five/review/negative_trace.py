"""Replay Theorem 39 and record only the branches sent to normalization.

Insert two output statements into a temporary translation unit. Keep every
original test and comparison. The trace is checked by check_negative.py.
"""
import argparse
import subprocess as sp
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parents[2]
SRC=ROOT/'oddsmall'/'negative11'
LOG=ROOT/'复核记录'/'十一边形'


def source():
    s=(SRC/'verify.cpp').read_text()
    for old,new in [
        ('                    shift++;',
         '                    std::cerr << "S " << m << " " << side << " " << low << " " << high << " " << x.lo() << " " << x.hi() << " " << y.lo() << " " << y.hi() << " " << u.lo() << " " << u.hi() << std::endl;'),
        ('                    if (high <= U / 4)',
         '                    std::cerr << "I " << m << " " << side << " " << low2 << " " << min(high,U/4) << " " << x.lo() << " " << x.hi() << " " << y.lo() << " " << y.hi() << " " << u.lo() << " " << u.hi() << std::endl;')]:
        if s.count(old)!=1:
            raise RuntimeError(('expected one specific site',old))
        s=s.replace(old,new+'\n'+old)
    return s


def run(cxx,out):
    with TemporaryDirectory(prefix='verify39-') as d:
        cpp=Path(d)/'trace.cpp'
        exe=Path(d)/'trace'
        cpp.write_text(source())
        sp.run([cxx,'-std=c++17','-O3','-Wall','-Wextra','-ffp-contract=off',
                '-fsanitize=undefined,address','-fno-sanitize-recover=all',
                '-D_GLIBCXX_ASSERTIONS','-I',SRC,cpp,'-o',exe],check=True)
        r=sp.run([exe],check=True,capture_output=True)
        if r.stdout!=(LOG/'asan'/'negative.txt').read_bytes():
            raise RuntimeError('The main replay differs from the recorded summary')
        if out:
            with out.open('xb') as f:
                f.write(r.stderr)
        elif r.stderr!=(LOG/'负中心用例.txt').read_bytes():
            raise RuntimeError('The normalization inputs differ from the stored trace')
        print('negative normalization input boxes',len(r.stderr.splitlines()))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cxx',default='c++')
    p.add_argument('--save',type=Path)
    args=p.parse_args()
    run(args.cxx,args.save)
