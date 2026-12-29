"""Test the graph using integer-line covers from a separate exact-cover enumeration."""
from pathlib import Path
import os
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'prime'))
from check_mixed import covers,require


def instances():
    for a,b,length in [(1,7,70),(5,11,96),(1,13,112),(7,13,113),(1,19,119),(5,17,127)]:
        for code in covers(a,b,length):
            p=[i for i in range(length) if (code>>i)&1]
            m=[i for i in range(length) if (code>>(i+length))&1]
            require(len(p)==len(m)>0)
            end=max(p)+a
            require(end==max(m)+b and end<length)
            yield ' '.join(map(str,[a,b,end+1,len(p),*p,*m]))+'\n'


if __name__=='__main__':
    with TemporaryDirectory() as temp:
        exe=Path(temp)/'test'
        sp.run([os.environ.get('CXX','c++'),'-O3','-std=c++17','-ffp-contract=off',
                '-fsanitize=undefined','-fno-sanitize-recover=all','-D_GLIBCXX_ASSERTIONS',
                ROOT/'check_walk.cpp','-o',exe],check=True)
        lines=list(instances())
        out=sp.check_output([exe],text=True,input=''.join(lines))
        require(out==f'line assignments {len(lines)} forced-column deletions {2*len(lines)} verified\n')
        print(out,end='')
