"""Reconstruct the h, step, parity and band index sets from the statements."""
from argparse import ArgumentParser
from math import gcd
from pathlib import Path
import re

BASE=Path(__file__).resolve().parents[3]/'复核记录/十七边形'


def need(test,*args):
    if not test:
        raise ValueError(*args)


def successes(items,limit):
    prev,total=-1,0
    for item in items.split():
        m=re.fullmatch(r'(\d+):(\d+)/(\d+)',item)
        need(m,item)
        level,hits,attempts=map(int,m.groups())
        need(prev<level<=limit and hits<=attempts,item)
        total+=hits
        prev=level
    need(prev>=0,items)
    return total


def progressions(path):
    # Read primitive steps modulo reversal, including every allowed parity.
    groups={(h,min(r,h-r),b) for h in range(9,51) if 3*17>h and h%3==0
            for r in range(h) if gcd(h,r)==1 for b in range(2) if b*h%2==0}
    rows={}
    for line in path.read_text().splitlines():
        m=re.fullmatch(r'n=17 h=(\d+) step=(\d+) beta=([01]) v=(\d+)/16 '
                       r'boxes=(\d+) certificates=(\d+) (.+)',line)
        need(m,line)
        h,r,b,k,n,c=map(int,m.groups()[:-1])
        key=h,r,b,k
        need(key not in rows and n>0 and c>0 and c==successes(m[7],10),line)
        rows[key]=n,c
    need(len(groups)==122 and set(rows)=={(*g,k) for g in groups for k in range(16)},path)
    print('ap',len(groups),'groups',len(rows),'bands',sum(n for n,c in rows.values()),
          'boxes',sum(c for n,c in rows.values()),'certificates')
    return rows


def offset():
    rows={}
    s=(BASE/'offset/offset.txt').read_text().splitlines()
    need(len(s)==384,len(s))
    for a,d in zip(s[::2],s[1::2]):
        m=re.fullmatch(r'n=17 beta=([01]) a=(\d+)/(\d+) leaves=(\d+) made=(\d+) unresolved=0 cpu \d+\.\d+',a)
        t=re.fullmatch(r'dual (\d+) (.+)',d)
        need(m and t,a,d)
        b,k,bands,n,c=map(int,m.groups())
        # cover.cpp calls add(...,1) for the centroid without increasing
        # visits[1]. Only beta=0 can have such an unprinted contribution.
        centers=c-successes(t[2],11)
        need(bands==64<<b and n>0 and 0<=int(t[1])<=n and c>0 and
             (centers==0 if b else centers>=0) and (b,k) not in rows,a,d)
        rows[b,k]=n,c,int(t[1]),centers
    need(set(rows)=={(b,k) for b in range(2) for k in range(64<<b)},'offset bands')
    for b in range(2):
        ns,cs,ds,ms=map(sum,zip(*(rows[b,k] for k in range(64<<b))))
        print('offset',b,64<<b,'bands',ns,'leaves',cs,'certificates',ds,'dual',ms,'centroid','unresolved 0')
        need(ns==(80420519,355067565)[b],ns)


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',type=Path,help='also compare freshly generated ap.txt')
    args=parser.parse_args()
    offset()
    old=progressions(BASE/'ap/ap.txt')
    need(tuple(map(sum,zip(*old.values())))==(614342521,11621057),'archived AP total')
    if args.fresh:
        new=progressions(args.fresh)
        different={key for key in new if old[key]!=new[key]}
        need(different=={(27,4,0,0),(30,7,1,0),(42,5,1,0)},'changed AP counts',different)
        same=set((BASE/'ap/ap.txt').read_text().splitlines()) & set(args.fresh.read_text().splitlines())
        need(len(same)==len(old)-len(different),'other AP differences')
        print('identical full records',len(same))
        for key in sorted(different):
            print('changed',*key,'old',*old[key],'new',*new[key])
