"""Independent checks of the local systems in sections 2, 4 and 5-7 of five/seventeen/缩减.md.
Requires z3-solver. No imports from the geometric search or saved search records.
"""
from functools import lru_cache
from itertools import combinations
import z3 as z


def sites(r):
    for i in range(-r, r+1):
        for k in range(max(-r, -r-i), min(r, r-i)+1):
            yield i, k


def orbit(solver, radius, flag):
    for i,k in sites(radius):
        # Row order comes directly from P(s-a)+P(s+b)+M(s)
        #                       and M(s+a)+M(s-b)+P(s).
        pos = [flag(i-1,k,1), flag(i,k-1,1), flag(i,k,-1)]
        neg = [flag(i+1,k,-1), flag(i,k+1,-1), flag(i,k,1)]
        for row in (pos,neg):
            for x,y in combinations(row,2):
                solver.add(z.Or(z.Not(x),z.Not(y)))
        solver.add(z.Or(pos) == z.Or(neg))
        if i == k == 0:
            solver.add(z.Or(pos))


def arc_test(mode, radius):
    """Test the wide box, or b=7a, keeping angles as exact linear expressions."""
    solver = z.SolverFor('QF_LRA')
    solver.set(timeout=90000)
    a, b, t = z.Reals('a b t')
    line = mode != 'wide'
    if line:
        solver.add(a > 1, 500*a < 503, b == 7*a)
        if mode == 'line':
            solver.add(z.Or(z.And(10*t >= 1, 100*t <= 53),
                            z.And(10*t <= -1, 100*t >= -53)))
    else:
        # Include the limiting half-turn, relaxing the geometric hypotheses.
        solver.add(a > 1, 20*a < 21, 2*b >= 17, 40*b < 341,
                   20*t >= 7, 100*t <= 51)

    def expression(i, k):
        # lo, hi enclose 1000*s for s=i*a-k*b. Use only integer arithmetic
        # to find all relevant copies of the excluded interval on the line.
        if line:
            i, k = i - 7*k, 0
            ends = (1000*i, 1006*i)
        else:
            ends = [i*x-k*y for x in (1000,1050) for y in (8500,8525)]
        return i*a-k*b, min(ends), max(ends)

    def flag(i, k, e):
        if line:
            return z.Bool(f'v_{i-7*k}_{e}')
        return z.Bool(f'v_{i}_{k}_{e}')

    @lru_cache(None)
    def occupied(i,k):
        s, lo, hi = expression(i,k)
        tests = []
        for r in range(lo//17000,hi//17000+2):
            u = s-17*r
            if mode == 'gap':
                tests.append(z.Or(u <= 0, u >= 2))
            else:
                tests.append(z.Or(u == 0, u <= -1, u >= 1))
        return z.And(tests)

    orbit(solver, radius, flag)
    for i,k in sites(radius+1):
        s, lo, hi = expression(i,k)
        for e in (1,-1):
            conditions = [occupied(i,k), occupied(i+e,k), occupied(i,k+e)]
            if mode != 'gap':
                # |e*s-t| modulo 17 must exceed 4 or 7/2. Even after a
                # shift of at most 0.53 all relevant integers are included.
                width = 8 if line else 7
                for r in range(lo//17000,hi//17000+2):
                    u = 2*(e*(s-17*r)-t)
                    conditions.append(z.Or(u < -width, u > width))
            solver.add(z.Implies(flag(i,k,e), z.And(conditions)))
    result = solver.check()
    print(mode,'radius',radius,result,flush=True)
    return result == z.unsat


def local(j, a, b, t, method, radius, label=0, side=0, shift=0):
    # Work in a finite patch of the covering lattice. Enforce both orbit
    # equations at each inner site. Missing equations outside can only relax it.
    solver = z.SolverFor('QF_LRA')
    solver.set(timeout=90000)
    chain = method == 'chain'
    pair = method == 'pair'
    line = pair and b == 4
    alpha, beta, tau, left, right = z.Reals('alpha beta tau left right')
    # All error inequalities are homogeneous. Keep the three variables real
    # and use no subdivision, sample rays or ordering of thresholds.
    if not chain:
        solver.add(alpha != 0, beta != 0)
        if j == 0 and b == 4:
            solver.add(alpha > 0, beta > 0, beta == 7*alpha if line else beta != 7*alpha)
        if j == 0 and b == 6:
            solver.add(alpha < 0, beta < 0)
        if pair:
            solver.add(left > 0, right > 0)

    @lru_cache(None)
    def flag(i, k, e):
        if line:
            # On 7a-b=17 the label i-7k determines the point modulo 17.
            return z.Bool(f'v_{i-7*k}_{e}')
        return z.Bool(f'v_{i}_{k}_{e}')

    @lru_cache(None)
    def allowed(i,k):
        l = (label+i*a-k*b+8) % 17 - 8
        if chain:
            if l == 0 and side:
                return False
            if j:
                return l != 1 and not (l == 2 and side < 0)
            return abs(l) != 1 or l*side >= 0
        v = i*alpha-k*beta
        if l == 0:
            return v == 0 if (i-k) % 6 == 0 else False
        if j:
            if l == 1:
                return False
            if l == 2:
                return v >= 0
        elif abs(l) == 1:
            return l*v >= 0
        return True

    orbit(solver, radius, flag)
    for i,k in sites(radius+1):
        l = label+a*i-b*k
        for e in (1,-1):
            x = flag(i,k,e)
            # Each chosen column forces three occupied sites, including the
            # outermost two layers where we omit the full equations.
            w = (e*(2*l-j)-t+17) % 34 - 17
            if abs(w) < 7:
                solver.add(z.Not(x))
                continue
            constraints = [allowed(i,k), allowed(i+e,k), allowed(i,k+e)]
            if chain:
                if label == 0 and ((e == -1 and l % 17 == 8) or
                                   (not j and e == 1 and l % 17 == 9)):
                    constraints.append(False)
                if abs(w) == 7 and side*e*w < 0:
                    constraints.append(False)
            elif abs(w) == 7:
                u = (1 if w > 0 else -1)*(e*(i*alpha-k*beta)-tau)
                if pair:
                    # For a finite nonempty collection the minimum witnesses
                    # m <= u < 2m for all u iff every u' < 2u on this side.
                    m = left if w < 0 else right
                    constraints.extend([m <= u, u < 2*m])
                else:
                    constraints.append(u > 0)
            solver.add(z.Implies(x,z.And(constraints)))
    if label:
        e = -1 if label == 8 else 1
        solver.add(flag(0,0,e))
        if shift:
            solver.add(z.Not(flag(2*shift,shift,e)))
    result = solver.check()
    print(method,j,a,b,t,radius,label,side,shift,result,flush=True)

    return result == z.unsat


def main():
    print('Z3',z.get_version_string())
    # Reject a broken encoding in which even the unpruned equations fail.
    # P and M on i-k == 0 (mod 3) give exactly one hit on each side.
    for period in (False, True):
        def flag(i, k, e):
            return z.Bool(f'v_{i-7*k}_{e}' if period else f'v_{i}_{k}_{e}')
        control = z.SolverFor('QF_LRA')
        orbit(control, 18, flag)
        for i,k in sites(19):
            for e in (-1,1):
                control.add(flag(i,k,e) == ((i-k)%3 == 0))
        if control.check() != z.sat:
            raise RuntimeError('orbit sanity check failed')
    print('Unpruned periodic assignment: sat on both lattices')
    results=[arc_test('wide',10), arc_test('gap',12), arc_test('line',12)]
    for j,t in [(0,3),(1,2),(1,4)]:
        for label in ([8,9] if not j else [8]):
            for side,shift in [(1 if label==8 else -1,0),(0,-1),(0,1)]:
                results.append(local(j,4,8,t,'chain',8,label,side,shift))
        results.append(local(j,4,8,t,'chain',8))
    for b,t in [(4,29),(5,31)]:
        results.append(local(0,3,b,t,'pair',18))
    for j,a,b,t in [(0,3,4,29),(0,2,6,31),(0,2,6,33),
                    (1,3,5,30),(1,3,5,32),(1,2,6,32),(1,2,6,0)]:
        results.append(local(j,a,b,t,'ratio',14))
    if len(results) != 27 or not all(results):
        raise RuntimeError('incomplete local exclusions')
    print('27 local contradictions verified')


if __name__=='__main__':
    main()
