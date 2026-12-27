"""Partial experiments only. No statement in the proof relies on this code."""
import argparse
from fractions import Fraction
from fixed import Sharp,fix

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('pair',choices=['11','12','22'])
    ap.add_argument('p',type=Fraction,help='A1/(-A2) in (1,2), as a rational')
    ap.add_argument('--branch',choices=['upper','lower'],default='lower')
    ap.add_argument('--steps',type=int,default=1)
    args=ap.parse_args()
    if not 1<args.p<2 or args.steps<=0:
        ap.error('p in (1,2), steps positive')
    i,j=map(int,args.pair)
    if args.branch=='upper' and args.pair!='12':
        ap.error('Only the 12 branch offers an upper case.')
    A=Sharp(i,j,6)
    try:
        fix(A,args.p,1 if args.branch=='upper' else 0)
        status=A.solve(args.steps)
        print('Exploratory run only',args.pair,args.p,args.branch,status)
    finally:
        A.close()

if __name__=='__main__':
    main()
