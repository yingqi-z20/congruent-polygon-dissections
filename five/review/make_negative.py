"""Regenerate optional normalized-case certificates. Requires numpy and scipy."""
import argparse
from pathlib import Path
import sys
from check_negative import Model, cases, verify
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'positive'))
from make_near import generate_for


def make(out):
    with out.open('x',encoding='ascii') as f:
        for code in cases():
            m=Model(code)
            generate_for(code,f,m,m.roots,m.possible)
    verify(out)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('new_file',type=Path)
    make(p.parse_args().new_file)
