"""Enumerate the 84 configurations; no trigonometric thresholds."""
from listangles import angles, small, phi
from characters import enum
from pure import O, Z, U
from math import gcd
from collections import Counter


def orders():
    expected=[{3,6,21,42},{6,28,42},{6,42}]
    for case,rows in enumerate(enum()):
        found={n for n,r,solutions in rows}
        assert found==expected[case]
        print('singular orders',case,sorted(found),'N <=',sum(map(phi,found)))
    counts={}
    for m in sorted(small()):
        for case,ns in angles(m):
            if not ns:continue
            counts[m,case]=len(ns)
            if m==21:
                for x,y,N,s in ns:
                    a={0,m//7,x,y}
                    assert any((k+7)%21 in a and (k+14)%21 in a for k in a)
    assert counts=={(21,0):4,(28,1):4,(42,0):20,(42,1):16,(42,2):12}
    print('angle counts',counts)


def jobs():
    for case,entries in angles(42):
        done=set()
        for k in range(42):
            if gcd(42,k)>1:continue
            r=k*6%42
            if r>21:continue
            for x,y,N,sing in entries:
                x,y=k*x%42,k*y%42
                if case==0 and x>y:continue
                d,c=[([x,y],[0]),([x],[0,y]),([],[0,x,y])][case]
                a=(0,r,*d)
                if N==12:
                    assert sing==[42]
                    shifts=[0]
                else:
                    assert N==14 and sing in ([3,21],[6,42])
                    j=14 if sing==[3,21] else 7
                    A=sum((U[j*t%42] for t in a),Z)
                    B=sum((U[-j*t%42] for t in c),Z)
                    assert A and B
                    shifts=[l for l in range(6) if A==sum((U[-j*(t+l)%42] for t in c),Z)]
                    # One successful l guarantees that all possible gamma are 42nd roots.
                    assert shifts
                for l in shifts:
                    b=min(tuple(sorted((t+l+6*q)%42 for t in c)) for q in range(7))
                    key=(a,b)
                    if key not in done:
                        done.add(key)
                        yield key

if __name__=='__main__':
    orders()
    print(Counter(len(a)for a,b in jobs()))
