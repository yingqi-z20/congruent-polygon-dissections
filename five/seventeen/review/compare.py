"""Compare fresh partial runs from five/replay17.py with the study archive.

Expected subdirectories are run-python/python, run-fixed/fixed, run-direct/direct.
"""
from argparse import ArgumentParser
from pathlib import Path
import re
from cells import RECORDS,check


def equal(x,y):
    check(x.read_bytes()==y.read_bytes(),x,y)


def run():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('parent',type=Path)
    args=parser.parse_args()
    for part in ('python','direct'):
        old=RECORDS/part
        new=args.parent/('run-'+part)/part
        files=sorted(p.name for p in old.iterdir() if p.is_file())
        check(files==sorted(p.name for p in new.iterdir() if p.is_file()),part)
        for name in files:
            equal(new/name,old/name)
        print(part,'byte identical',len(files),'files')
        print((new/'summary.txt').read_text(),end='')
        if part=='python':
            print((new/'constants.txt').read_text(),end='')
    old=RECORDS/'fixed'
    new=args.parent/'run-fixed/fixed'
    for f in ['summary.txt','raw/rot.txt','raw/rot.err']:
        equal(new/f,old/f)
    def normalize(folder):
        raw=''.join((folder/f'raw/h3_{i}.txt').read_text() for i in range(16))
        check(raw==(folder/'h3.txt').read_text(),'band concatenation')
        return re.sub(r' cpu [0-9]+\.[0-9]+$','',raw,flags=re.M)
    check(normalize(new)==normalize(old),'threefold counts')
    print('fixed rotation and summary byte identical, h3 stdout equal except cpu times')
    print((new/'summary.txt').read_text(),end='')
    for f in ['tail7.txt','verified7.txt']:
        equal(args.parent/f,RECORDS/'mixed'/f)
    equal(args.parent/'verified7.txt',RECORDS/'mixed/verified7-gcc.txt')
    equal(args.parent/'grid.txt',RECORDS/'grid/audit.txt')
    print('stage7 output, tail and grid audit byte identical')
    print((args.parent/'verified7.txt').read_text().splitlines()[-1])


if __name__=='__main__':
    run()
