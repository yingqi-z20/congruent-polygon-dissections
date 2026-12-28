"""Optional certificate generator for check_near.py. Requires NumPy and SciPy."""
import argparse
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from check_near import Model, CASES, UNIFORM, possible, verify, verify_leaf, U, box, check, length


def generate(abc, stream, uniform=False):
    generate_for(abc, stream, Model(abc, uniform), (None,-2,-1,0,1,2), possible)


def generate_for(abc, stream, problem, roots, solve):
    """LP-guided proposal only. Each proof is rechecked by its own model."""
    rules = []
    calls = 0

    def emit(*xs):
        print(*xs,file=stream)

    def suggest(rows):
        a = np.array(rows,dtype=float)/U
        # Minimize the largest defect, treating all box constraints as rows.
        res = linprog([0]*6+[1], np.column_stack([a[:,:6], -np.ones(len(rows))]),
                      -a[:,6], bounds=(None,None), method='highs-ds',
                      options={'primal_feasibility_tolerance':1e-9,
                               'dual_feasibility_tolerance':1e-9})
        check(res.success, res.message)
        if res.fun <= 1e-8:
            return (*res.x[:6].tolist(), 1.)
        mul = [round(-m*2**42) for m in res.ineqlin.marginals]
        terms = [(i,t) for i,t in enumerate(mul) if t>0]
        verify_leaf(rows,terms)
        emit("F",*(k for pair in terms for k in pair))
        return None

    def split(v):
        def fits(block):
            return all(sum(i*x for i,x in zip(r,v))<=U*1e-8 for r in block)
        for label, options in sorted(enumerate(rules),key=lambda t:len(t[1])):
            if not any(fits(option) for option in options):
                emit("R",label)
                return options
        best = None
        for root in roots:
            off = set()
            def candidate(q):
                block = problem.column(root,q)
                if block is None:
                    return False
                if not fits(block):
                    off.add(q)
                    return False
                return True
            if solve(root,candidate,1200):
                continue
            def remaining(q):
                return q not in off and problem.column(root,q) is not None
            for q in sorted(off, key=lambda t:(length(*t[:2]), t), reverse=True):
                off.remove(q)
                if solve(root,remaining,1200):
                    off.add(q)
            check(not solve(root, remaining,1200), "inexact cut")
            if best is None or len(off)<len(best[1]):
                best = (root,sorted(off))
            if len(off)<=1:
                break
        if best is not None:
            root,choices = best
            emit("C",3 if root is None else root,*(k for q in choices for k in q))
            blocks = [problem.column(root,q) for q in choices]
            rules.append(blocks)
            return blocks
        raise ValueError((abc, "no cut", v))

    def branch(rows):
        nonlocal calls
        calls += 1
        check(calls<30000, "large search")
        v = suggest(rows)
        if v is None:
            return
        for extra in split(v):
            branch(rows+extra)

    emit("A",*abc)
    for i in range(6):
        for sign in (-1,1):
            emit("B",i,sign)
            branch(problem.rows+(box(i,sign,1),))
    problem.column.cache_clear()
    print(abc, "calls", calls, "rules", len(rules), flush=True)


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--uniform', action='store_true')
    parser.add_argument('new_file', type=Path)
    args = parser.parse_args()
    output = args.new_file
    with output.open("x",encoding="ascii") as f:
        for case in UNIFORM if args.uniform else CASES:
            generate(case,f,args.uniform)
    verify(output,args.uniform)
