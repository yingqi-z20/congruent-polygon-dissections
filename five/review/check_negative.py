"""An independent verifier for the normalized subproblems in Theorem 39.

Reads integer boxes recorded by negative_trace.py. No C++ solver, numerical
optimization, or nonstandard Python package is used in the verification.
"""
import argparse
from collections import Counter
from functools import cache
import importlib.util
from itertools import product
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
LOG=ROOT/'复核记录'/'十一边形'
spec=importlib.util.spec_from_file_location('near',HERE.parent/'positive'/'check_near.py')
near=importlib.util.module_from_spec(spec)
spec.loader.exec_module(near)
U=near.U
K=69*2**24
S=near.S
box=near.box
normal=near.normal
check=near.check
length=near.length
hits=near.hits
lift=near.lift
TRACE=LOG/'负中心用例.txt'
PROOF=HERE/'negative.proof'


def intervals(path):
    counts=Counter()
    data=set()
    for line in path.read_text(encoding='ascii').splitlines():
        kind,*nums=line.split()
        mode,side,lo,hi,A,B,C,D,T,V=map(int,nums)
        check(mode in (3,-3,4) and side in (0,1),line)
        check(0<=lo<=hi<=U and 0<=A<=B and 0<=C<=D and 0<=T<=V,line)
        counts[kind,mode,side]+=1
        if kind=='S':
            # The endpoint estimate z<=C3 cuts down the upper z bound.
            check(mode==3 and lo>=U//2 and 3*(normal(3)[0]+1)<2*U,line)
            check(11*K-K//32<=min(A,C) and max(B,D)<=11*K,line)
            check(14*K-K//32<=T<=V<=14*K+K//32,line)
            continue
        check(kind=='I' and hi<=U//4,line)
        triple=[]
        signs=[]
        for a,b in ((A,B),(C,D),(T,V)):
            n=(a+b+2*K)//(4*K)
            check(2*n*K-K//128<=a<=b<=2*n*K+K//128,line)
            triple.append(n)
            signs.append(int(a>=2*n*K)-int(b<=2*n*K))
        triple[2]%=11
        data.add((0,mode,side,*triple,*signs))
    expected={('I',m,s):num for m,num in [(3,17),(-3,14),(4,95)] for s in (0,1)}
    expected.update({('S',3,s):2 for s in (0,1)})
    check(counts==expected and len(data)==252,(counts,len(data)))
    return sorted(data)


def cases(path=TRACE):
    # Shift cases cover all 4 shifted input boxes. The exact sign
    # conditions of the 252 integer boxes are recovered from the trace.
    for side,k,ban,sign in product((0,1),range(3),(4,-4),(-1,1)):
        yield (1,side,k,ban,sign)
    yield from intervals(path)


def split_root(root):
    # Y anchors 4 and 5 have codes 14,15. X_j has code 100+j.
    return (False,root-10) if root<50 else (True,root-100)


def assigning(root,enabled,budget,R):
    """Search by a set of unmatched inner rows, storing each row once."""
    xp,_=split_root(root)
    cells=0

    def visit(required,covered):
        nonlocal cells
        if not required:
            return True
        cells+=1
        if budget is not None and cells>budget:
            return True
        choice=None
        for r in sorted(required, key=lambda x:(length(*x[:2]),x)):
            ways=[]
            for col in near.labels(r):
                if covered.isdisjoint(hits(col)) and enabled(col):
                    ways.append(col)
            if not ways:
                return False
            if choice is None or len(ways)<len(choice):
                choice=ways
            if len(choice)==1:
                break
        return any(extend(q,required,covered) for q in choice)

    def extend(q,required,covered):
        taken=set(hits(q))
        twins={(i,j,-s) for i,j,s in taken if length(i,j)<=R}
        occupied=taken|covered
        return visit((required|twins)-occupied,occupied)

    if xp:
        return extend((0,0,1),set(),set())
    return visit({(0,0,1),(0,0,-1)},set())


class Model:
    def __init__(self,code):
        self.shift=code[0]
        self.radius=3 if self.shift else 7
        rows=[box(i,s,-1) for i in range(6) for s in (1,-1)]
        rows.append(box(0,-1))
        if self.shift:
            _,self.side,self.segment,self.ban,sign=code
            rows.extend([box(0,1),box(3,1),box(4,1),box(5,-sign),
                         lift(1,1,1-2*self.side)])
            Y=(4,5)
            X=(4,-4,5,-5)
        else:
            _,mode,self.side,self.a,self.b,self.t,sa,sb,st=code
            if self.a+self.b==2:
                rows.append(lift(1,-1,-1))
            if self.a==self.b:
                rows.append(lift(1,1,1-2*self.side))
            for k,sign in enumerate((sa,sb,st),3):
                if sign:
                    rows.append(box(k,-sign))
            Y=range(abs(mode)+1,6)
            X={3:(0,1,2,3),-3:(-1,0,2,3),4:(0,1,2,3,4)}[mode]
        self.roots=[j+10 for j in Y]+[j+100 for j in X]
        for j in X:
            if not self.shift:
                c,s=normal(2*j)
                rows.append((0,-c,-s,0,0,0,-16))
            rows.extend(self.project(True,j,(0,0,1)))
        self.rows=tuple(rows)

    def project(self,xp,j,col):
        i,k,e=col
        for dest in range(4):
            target=int(dest==3)
            a=e*i+(dest==0)
            b=-e*k-(dest==1)
            t=target-e*xp
            f=abs(a)+abs(b)+abs(t)
            if self.shift:
                if (a+b)%2:
                    continue
                for sig in (-1,1):
                    c,s=normal(2*e*j+sig)
                    # In (11) z lies in [1/2+k/18,1/2+(k+1)/18].
                    # Clear the exact denominator 36 before rounding.
                    d=36*sig*S+(19+2*self.segment)*s
                    slack=(2*U*f*(f+3)+7*64-1)//(7*64)+256
                    r=(0,36*(target-xp)*c,36*t*s,a*d,b*d,t*d,
                       -36*slack-f*(abs(s)+1))
                    yield r
                    if not xp and j==4 and target and col==(0,0,1):
                        yield tuple(-x for x in r[:6])+(r[6],)
            else:
                nominal=e*j+a*self.a+b*self.b+t*self.t
                for sig in (-1,1):
                    c,s=normal(2*nominal+sig)
                    u,v=normal(2*e*j+sig)
                    slack=(2*U*f*(f+3)+7*256-1)//(7*256)+128
                    yield ((1-xp)*u-(1-target)*c,target*c-xp*u,target*s-e*xp*v,
                           sig*S*a,sig*S*b,sig*S*t,-slack)

    def positive(self,i,k):
        # side 0: alpha<beta<0, side 1: beta<alpha<0
        a = -i if not self.side else k
        b = k-i
        return min(a,b)>=0 and max(a,b)>0

    @cache
    def column(self,root,col):
        i,k,e=col
        check(root in self.roots and e in (-1,1) and length(i,k)<=self.radius+1,col)
        xp,j=split_root(root)
        rows=[]
        if self.shift:
            if xp:
                if j==self.ban and col==(1,1,-1):
                    return None
                if abs(j)==4 and e==1 and not (i-k)%2:
                    s=1 if j==4 else -1
                    if self.positive(s*i,s*k):
                        return None
                    rows.append(lift(i,k,s))
            else:
                if not i and not k and (e==-1 or j==5):
                    return None
                for u,v,_ in hits(col):
                    if not (u-v)%2:
                        if self.positive(u,v):
                            return None
                        rows.append(lift(u,v,1))
        elif not xp:
            gap=12-2*j
            for u,v,_ in hits(col):
                x=(u*self.a-v*self.b)%11
                if 0<x<gap:
                    return None
                if x==0:
                    if (u-v)%6 or (self.a==self.b and u==v!=0):
                        return None
                    rows.extend((lift(u,v,-1),lift(u,v,1)))
                if x==gap:
                    rows.append(lift(u,v,-1))
        rows.extend(self.project(xp,j,col))
        return tuple(rows)

    def possible(self,root,enabled,budget=None):
        return assigning(root,enabled,budget,self.radius)


def verify(file,trace=TRACE):
    lines=iter(file.read_text(encoding='ascii').splitlines())
    stats=[Counter(),Counter()]

    def read(want=None):
        tag,*raw=next(lines).split()
        check(want is None or want==tag,(want,tag))
        return tag,tuple(map(int,raw))

    def visit(rows):
        key,payload=read()
        if key=='F':
            check(len(payload)%2==0,payload)
            near.verify_leaf(rows,list(zip(payload[::2],payload[1::2])))
            count['leaves']+=1
            return
        if key=='R':
            check(len(payload)==1 and 0<=payload[0]<len(rules),payload)
            alts=rules[payload[0]]
        else:
            check(key=='C',key)
            root,*v=payload
            check(root in model.roots and len(v)%3==0,payload)
            cols=list(zip(v[::3],v[1::3],v[2::3]))
            check(len(cols)==len(set(cols)),('duplicate column',cols))
            alts=[model.column(root,q) for q in cols]
            check(None not in alts,cols)
            def valid(q):
                return q not in cols and model.column(root,q) is not None
            check(not model.possible(root,valid),('unproved choice',root,cols))
            rules.append(alts)
            count['rules']+=1
        count['nodes']+=1
        for alt in alts:
            visit(rows+alt)

    for code in cases(trace):
        check(read('A')[1]==code,code)
        model=Model(code)
        count=stats[model.shift]
        count['cases']+=1
        rules=[]
        for i,s in product(range(6),(-1,1)):
            check(read('B')[1]==(i,s),('face',i,s))
            count['faces']+=1
            visit(model.rows+(box(i,s,1),))
        model.column.cache_clear()
    check(next(lines,None) is None,'trailing record')
    for title,f in zip(('integer','shift'),stats):
        print(title,*(f'{k}={f[k]}' for k in ('cases','faces','leaves','rules','nodes')))
    print('negative normalization: all boxes and faces verified')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('proof',type=Path,nargs='?',default=PROOF)
    p.add_argument('--trace',type=Path,default=TRACE)
    args=p.parse_args()
    verify(args.proof,args.trace)
