"""Independent arithmetic checks for the 42-period angular tables.

This reads the three *tables*, not Lean's tests. It does not assume that the
tables exhaust all inputs. The mathematical reductions in the surrounding
theorems are outside the scope of this script. No float arithmetic or CAS.
"""
from collections import Counter
from itertools import product, combinations
from math import gcd
from pathlib import Path
import re

HEPTA = Path(__file__).resolve().parents[2]/"formal"/"Hepta"
N, PRIME, ROOT = 42, 2689, 10
UNITS = [j for j in range(N) if gcd(j,N)==1]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def coeffs():
    """Integer power-basis residues modulo Phi_42 = Phi_6(X^7)/Phi_6(X)."""
    raw = [0]*15
    raw[0],raw[7],raw[14] = 1,-1,1
    poly = [0]*13
    for k in range(12,-1,-1):
        poly[k] = raw[k+2]
        for j,c in enumerate((1,-1,1)):
            raw[k+j] -= c*poly[k]
    require(raw==[0]*15 and poly[-1]==1, "cyclotomic quotient")
    powers = []
    p = [1]+[0]*11
    for j in range(N):
        powers.append(tuple(p))
        times_x = [0]+p
        p = [v-p[-1]*c for v,c in zip(times_x,poly[:-1])]
    require(tuple(p)==powers[0] and len(set(powers))==N, "period")
    require(all(PRIME%i for i in range(2,52)), "prime")
    require(len({pow(ROOT,j,PRIME) for j in range(N)})==N and pow(ROOT,N,PRIME)==1,
            "order of the finite root")
    for j,p in enumerate(powers):
        require(sum(x*pow(ROOT,i,PRIME) for i,x in enumerate(p))%PRIME==pow(ROOT,j,PRIME),
                ("specialisation of power",j))
    return powers


Z = coeffs()
# The coefficient vectors below represent z^d + z^(-d).
PAIR = [tuple(x+y for x,y in zip(Z[d],Z[-d])) for d in range(N)]
R = [pow(ROOT,j,PRIME) for j in range(N)]


def words(major, w):
    a,b,c=w
    return ((0,a,b,c),(0,)) if major==4 else ((0,a,b),(0,c))


def singular(g, h, k):
    # Expand squared lengths through all *unordered pairs*, including any
    # repeated positions. Constant diagonal contributions are len(g)-len(h).
    pos = [PAIR[(a-b)*k%N] for a,b in combinations(g,2)]
    neg = [PAIR[(a-b)*k%N] for a,b in combinations(h,2)]
    return all((len(g)-len(h) if j==0 else 0)
               + sum(v[j] for v in pos) - sum(v[j] for v in neg)==0 for j in range(12))


def finite(g, h, k):
    def square(side):
        return sum(R[k*t%N] for t in side)*sum(R[-k*t%N] for t in side)%PRIME
    return square(g)==square(h)


def canonical(g,h):
    # Sort the two multisets separately. Each new origin must be an element
    # of its own group. Both groups must use the same primitive generator.
    def place(side, u):
        return min(tuple(sorted(u*(x-y)%N for x in side)) for y in side)
    return min((place(g,u),place(h,u)) for u in UNITS)


def read_tables():
    def source(module):
        return (HEPTA/(module+".lean")).read_text(encoding="utf-8")
    def tables(s, pattern):
        a,b=s.split("else [")
        return {m:[tuple(map(int,r)) for r in re.findall(pattern,part)]
                for m,part in [(4,a),(3,b)]}
    catalog = tables(source("Catalog42").split("def catalog (")[1].split("def Word.listed")[0],
                     r"⟨(\d+),(\d+),(\d+)⟩")
    phases = tables(source("Narrow42").split("def candidates (")[1].split("variable {g")[0],
                    r"⟨⟨(\d+),(\d+),(\d+)⟩,(\d+),(\d+)⟩")
    raw = source("Run42").split("def runs : List Run := [")[1].split("]")[0]
    runs = []
    for line in raw.strip().splitlines():
        steps = re.findall(r"⟨(true|false),(\d+)⟩",line)
        require(len(steps)==4, "four moves per row")
        runs.append(tuple((f=="true",int(e)) for f,e in steps))
    require(len(runs)==26 and len(set(runs))==26, "run table")
    return catalog,phases,runs


def catalog_check(m,catalog):
    classes = Counter()
    exact_pairs = Counter()
    tests = kept = 0
    for w in product(range(N),repeat=3):
        tests+=1
        if gcd(21,*w)>1:
            continue
        kept+=1
        g,h=words(m,w)
        exact=(singular(g,h,1),singular(g,h,2))
        modular=(finite(g,h,1),finite(g,h,2))
        if any(exact):
            exact_pairs[exact]+=1
        require(exact==modular, ("finite and exact tests differ",m,w,exact,modular))
        if any(modular):
            classes[canonical(g,h)]+=1
    keys=[canonical(*words(m,w)) for w in catalog]
    require(len(set(keys))==len(keys)==(8 if m==4 else 7)
            and set(keys)==classes.keys(), ("representatives",m))
    print(f"{m}+{5-m}: {tests} ordered triples, {kept} after gcd, "
          f"{sum(classes.values())} modular, {sum(exact_pairs.values())} exact, {len(classes)} orbits")
    print(" singular at 1 only / 2 only / both:",*[exact_pairs[s] for s in
          [(True,False),(False,True),(True,True)]])
    return {w:classes[key] for w,key in zip(catalog,keys)}


def phase_test(m,w,k,t):
    g,h=words(m,w)
    # d=z^7. Compare d^(k*t) sum d^(kg) and sum d^(-kh).
    lhs = [Z[7*k*(t+a)%N] for a in g]
    rhs = [Z[-7*k*a%N] for a in h]
    return all(sum(v[j] for v in lhs)==sum(v[j] for v in rhs) for j in range(12))


def phase_check(m,row):
    a,b,c,k,t=row
    w=(a,b,c)
    require(k in (1,2) and 0<=t<6, ("phase input",row))
    g,h=words(m,w)
    if k==2:
        require(m==4 and not any(finite(g,h,r) for r in range(1,N,2)),("odd",row))
    found={i for i in range(6) if phase_test(m,w,k,i)}
    require(found=={i for i in range(6) if k*(t-i)%6==0},("phase",row,found))
    return found


def placements(m,w,phases):
    # Enumerate unordered partners. In a mixed pair use the majority piece
    # as prototype. Renumber by putting the first, then the second, in place.
    a,b,c=w
    angle=[0,a,b,0,c]
    minor={3} if m==4 else {3,4}
    for x,y in combinations(range(5),2):
        mixed=(x in minor)!=(y in minor)
        p,q=(y,x) if mixed and x in minor else (x,y)
        order=list(range(5))
        for i,j in [(0,p),(1,q)]:
            u=order.index(j)
            order[i],order[u]=order[u],order[i]
        for h in sorted(phases):
            ell=(h+angle[p])%6
            if (angle[q]+ell if mixed else angle[q]-angle[p])%6:
                continue
            result=[]
            for i in order[1:]:
                flip=(p in minor)!=(i in minor)
                offset=(-angle[q] if mixed else ell) if flip else -angle[p]
                result.append((flip,(angle[i]+offset)%N))
            yield tuple(result), (p,q,ell)


def main():
    catalog,phases,runs=read_tables()
    exceptional={(1,13,3),(2,16,9)}
    require(set(w[:3] for w in phases[4])==set(catalog[4]) and len(phases[4])==8,"phases 4")
    require(set(w[:3] for w in phases[3])==set(catalog[3])-exceptional
            and len(phases[3])==5,"phases 3")
    for side in words(3,(2,16,9)):
        require(all(sum(Z[7*t%N][j] for t in side)==0 for j in range(12)), "double zero")
    reached=Counter()
    for m in [4,3]:
        counts=catalog_check(m,catalog[m])
        for w,count in counts.items():
            if m==3 and w in exceptional:
                print(" ",str(w).ljust(14),f"{count:4}","excluded by", "X42" if w[0]==1 else "double zero")
                continue
            row,=[v for v in phases[m] if v[:3]==w]
            found=phase_check(m,row)
            local=[]
            for run,witness in placements(m,w,found):
                require(run in runs,("missing run",m,w,witness,run))
                j=runs.index(run)
                reached[j]+=1
                local.append((j,witness))
            print(" ",str(w).ljust(14),f"{count:4}","phase",sorted(found),"run and (p,q,l)",sorted(local))
    require(reached==Counter(range(26)),("run multiplicities",reached))
    print(sum(reached.values()),"qualified triples, all 26 normalized rows reached.")
    print("Checks only angular arithmetic. Exclusions and geometric implications require Lean.")


if __name__=="__main__":
    main()
