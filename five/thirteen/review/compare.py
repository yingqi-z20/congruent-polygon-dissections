"""For each accepted node compare all exact vertices and the row sets.

The witness on each fiber is bounded below and above by affine functions
of (x,y). Intersect each graph with its dominance region to recover 3D
vertices without an incidence test on any 3D facets.
"""
from collections import Counter
from math import gcd
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
sys.path.insert(0,str(HERE.parents[2]/'oddsmall'))
import planar
import verify_direct11 as common
import verify_direct13 as old
import inspect
import verify_gap as gap


def check(ok,reason):
    if not ok:
        raise ValueError(reason)


def as_3d(p,f):
    # The original third coordinate is g=2*t.
    x,y,h=p
    z=2*planar.form(f,p)
    u,v,d=planar.S*x,planar.S*y,planar.S*h
    w=gcd(u,v,z,d)
    return u//w,v//w,z//w,d//w


def vertices(P,L,H):
    out=set()
    for bounds,lower in ((L,True),(H,False)):
        for f in bounds:
            V=P
            for k in reversed(bounds):
                if f==k:
                    continue
                line=planar.minus(f,k) if lower else planar.minus(k,f)
                V=planar.cut(V,line)
                if not V:
                    break
            for p in V:
                out.add(as_3d(p,f))
    return tuple(sorted(out))


def task(e,g,r):
    seen=Counter()
    def remember(used,required,v):
        seen[frozenset(used),frozenset(required),tuple(sorted(v))]+=1
    strict=gap.STRICT
    initial=gap.initial()  # g>=0 and g<=2 remain constraints, both closed.
    try:
        gap.STRICT=strict[:3]
        if e==0:
            common.run(r,e,g,initial,remember)
        else:
            case, = [row for row in old.TESTS if (row[1],row[2],row[-1])==(e,g,r)]
            # Observe the original, unmodified file after its feasibility test.
            source,first=inspect.getsourcelines(old.run)
            line,=[first+k for k,s in enumerate(source) if 'assert pending,' in s]
            def trace(fr,event,arg):
                if event=='line' and fr.f_lineno==line:
                    d=fr.f_locals
                    remember(d['used'],d['pending'],d['B'][0])
                return trace
            def enter(fr,event,arg):
                if fr.f_code.co_filename==old.__file__ and fr.f_code.co_name=='visit':
                    return trace
            prev=sys.gettrace()
            try:
                sys.settrace(enter)
                old.run(*case,initial)
            finally:
                sys.settrace(prev)
    finally:
        gap.STRICT=strict
    n=sum(seen.values())
    points=sum(len(k[2])*v for k,v in seen.items())
    def compare(used,required,P,L,H):
        current=frozenset(used),frozenset(required),vertices(P,L,H)
        check(seen[current]>0,('unmatched projected node',e,g,current))
        seen[current]-=1
        if not seen[current]:
            del seen[current]
    planar.run(e,g,r,True,compare)
    check(not seen,('unmatched original nodes',e,g,len(seen)))
    print('identical nodes',n,'vertex occurrences',points,flush=True)
    old.feasible.cache_clear()
    common.feasible.cache_clear()
    return n,points


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('keep assertions enabled')
    old.constants()
    results=[task(*case) for case in planar.CASES]
    print('verified',sum(x for x,y in results),'nodes,',sum(y for x,y in results),'vertex occurrences')

