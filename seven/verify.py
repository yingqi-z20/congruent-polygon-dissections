"""Regular heptagon in five congruent parts: rotation partner, case R.
Run with python-flint 0.9.0 and a C++17 compiler. See 证明.md.
"""
import json
import sys
import subprocess
from collections import Counter,defaultdict
from math import floor, ceil
from pathlib import Path
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Enable Python assertions")
from flint import acb,arb,ctx,fmpq
from angles42 import orders,jobs
from pure import Board,O,Z,U,K,P
from macaulay import krank,mrank,val,jac

root=Path(__file__).resolve().parent
ctx.prec=144
ctx.threads=1

def directions():
    data=defaultdict(list)
    for line in (root/"directions.jsonl").read_text().splitlines():
        j,anchor,L,*cols=json.loads(line)
        assert 0<=j<84 and 0<=anchor<3 and len(cols)==3
        q=[K(row[1:])/row[0] for row in cols]
        assert q[anchor]==O and all(x.degree()<12 for x in q)
        data[j].append((L,q))
    return data

def full(L,q):
    def conj(f):return sum((v*U[-k] for k,v in enumerate(f)),Z)
    return [c for u in q for c in (u,(conj(u)*U[-L%42])%P)]

def box(L,q):
    # Outer bounds for eta^L q_i, where eta=exp(pi i/42).
    def unit(k):
        angle=fmpq(k,42)
        return acb(arb.cos_pi_fmpq(angle),arb.sin_pi_fmpq(angle))
    def bounds(t):
        v=t*2**30
        a=floor(float(v))-2
        b=ceil(float(v))+2
        assert a<v and v<b
        return [a,b]
    out=[]
    for f in q:
        val=sum((unit(L+2*k)*v for k,v in enumerate(f)),acb(0))
        out.extend(bounds(val.real))
        out.extend(bounds(val.imag))
    return out

def check(job,points,counts):
    b=Board(*job)
    N=len(b.s)
    assert N in (12,14) and (N==12)==(not points)
    counts['groups',N]+=1
    z,n=b.normalize()
    vs=[]
    for L,q in points:
        allvals=full(L,q)
        v=[allvals[k]for k in b.keep]
        assert any(v)
        assert [val(f,v)for f in z]==allvals
        for old in vs:
            assert krank([v,old])==2
        vs.append(v)
    used=set()
    num=0
    for sig,eq in b.systems():
        num+=1
        # Lower bound via independent evaluations and tangent derivatives.
        hits=[i for i,v in enumerate(vs) if all(not val(f,v)for f in eq)]
        used.update(hits)
        dim=len(hits)
        if dim==1:
            v=vs[hits[0]]
            r=krank([jac(f,v,n)for f in eq])
            assert r in (n-1,n-2)
            dim=n-r
        assert dim<=2
        # Upper bound from an exact rank computation in F_1009.
        for d in (4,5,6):
            corank=mrank(n,d,eq)
            assert corank>=dim
            if corank==dim:break
        else:raise AssertionError((job,sig,dim,corank))
        counts['degree',d]+=1
        counts['nullity',dim]+=1
        counts['systems',N]+=1
    assert num==(8 if N==12 else 13)
    assert used==set(range(len(vs)))
    b.term.cache_clear()

def main():
    orders()
    counts=Counter()
    extra=[]
    cases=list(jobs())
    assert len(cases)==84
    data=directions()
    for j,job in enumerate(cases):
        points=data[j]
        check(job,points,counts)
        a,b=job
        print('angles',j,a,b,'directions',len(points),flush=True)
        for L,q in points:
            if any(b0%6==0 and not q[i+len(a)-2] for i,b0 in enumerate(b)):
                counts['mirror']+=1
                continue
            extra.append([j,len(a),*a,*b,*box(L,q)])
    assert len(extra)==42 and counts['mirror']==36
    print(dict(counts),flush=True)
    with TemporaryDirectory() as folder:
        exe=Path(folder)/"scale"
        subprocess.run(['c++','-std=c++17','-O3','-Wall','-Wextra',
                        str(root/'scale.cpp'),'-o',str(exe)],check=True)
        text=''.join(' '.join(map(str,row))+'\n' for row in extra)
        proc=subprocess.run([str(exe)],check=True,input=text,capture_output=True,text=True)
        print(proc.stdout)
        assert proc.stdout.splitlines()[-1]==f'lines={len(extra)} failures=0'
    print('Rotation partner R checked.')

if __name__=='__main__':
    main()
