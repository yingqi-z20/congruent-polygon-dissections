"""Exhaustive type inventory and deterministic proof sample for mixed.md."""
from collections import Counter
import gzip
import json
from pathlib import Path
import sys

base = Path(__file__).resolve().parents[1] / 'triangle7'
sys.path.insert(0, str(base))
import mixed_certificate as proof

cases = proof.enumerate_types()
counts, tested = Counter(), Counter()
for stem in ('twist','mixed'):
    with gzip.open(base / (stem + '_witness.jsonl.gz'), 'rt', encoding='ascii') as stream:
        for i, line in enumerate(stream):
            data = json.loads(line)
            name, H, X, F, A, cuts = data
            p = cases.pop(name)
            assert proof.code(p) == name
            assert bool(proof.twist(p)) == (stem == 'twist')
            assert all(1 <= abs(k) <= len(A) for cut in cuts for k in cut)
            assert all(0 <= a < len(X) and 0 <= b < 7 for pair in F for a,b in pair)
            counts.update(cases=1, tests=len(X), equalities=len(F), cuts=len(cuts))
            if stem == 'twist' or i % 97 == 0:
                x, f, c = proof.check(data, p)
                tested.update(cases=1, tests=x, equalities=f, cuts=c)
                print('replayed',name,x,f,c,flush=True)
assert not cases
assert counts == Counter(cases=2366, tests=175207, equalities=10435, cuts=153648)
print('All types, inventory only', dict(counts))
print('SAT and linear inequalities recomputed', dict(tested))
