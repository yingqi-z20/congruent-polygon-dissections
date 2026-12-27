"""Check an integer solution against compressed sparse equations.
For ordinary chamber variables pass --expand OUTPUT to use complementary coding.
For endpoint variables invoke the separate integration program.
"""
import argparse, struct
from pathlib import Path
if not __debug__: raise RuntimeError("Keep assertions enabled")
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('matrix',type=Path)
parser.add_argument('solution',type=Path)
parser.add_argument('--expand',type=Path)
args=parser.parse_args()
with args.solution.open() as stream:
    B=int(next(stream))
    assert B>0 and B%2==0
    x=[B//2]+list(map(int,stream))
with args.matrix.open('rb') as stream:
    m,n,N=struct.unpack('=iii',stream.read(12))
    assert n+1==len(x)
    header=stream.read(4*(N+1))
    z=[0]*m
    nnz=0
    while data:=stream.read(12*131072):
        for i,j,w in struct.iter_unpack('=iii',data):
            assert 0<=i<m and 0<=j<=n
            z[i]+=w*x[j]
            nnz+=1
    assert not any(z)
    print(f'All {m} rows with {nnz} entries hold. Denominator {B}.')
if args.expand:
    x.append(0)
    with args.expand.open('w') as dst:
        print(B,file=dst)
        for (k,) in struct.iter_unpack('=i',header[4:]):
            assert abs(k)<=n+1
            print(x[k] if k>=0 else B-x[-k],file=dst)
