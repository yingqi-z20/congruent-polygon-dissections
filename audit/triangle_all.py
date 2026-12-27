"""Replay each mixed-orientation local certificate exactly once, in a process pool."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
import gzip
import json
from pathlib import Path
import sys

base = Path(__file__).resolve().parents[1] / 'triangle7'
sys.path.insert(0, str(base))
import mixed_certificate as proof


def replay(line, case):
    data = json.loads(line)
    x, f, c = proof.check(data, case)
    return data[0], x, f, c


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('-j', type=int, default=2)
    args = parser.parse_args()
    cases = proof.enumerate_types()
    jobs = {}
    with ProcessPoolExecutor(max_workers=args.j) as pool:
        for stem in ('twist', 'mixed'):
            with gzip.open(base / (stem + '_witness.jsonl.gz'), 'rt', encoding='ascii') as src:
                for line in src:
                    name = json.loads(line)[0]
                    p = cases.pop(name)
                    assert name == proof.code(p) and bool(proof.twist(p)) == (stem == 'twist')
                    jobs[pool.submit(replay, line, p)] = name
        assert not cases
        total = Counter()
        for i, job in enumerate(as_completed(jobs), 1):
            name, x, f, c = job.result()
            assert name == jobs[job]
            total.update(cases=1, tests=x, equalities=f, cuts=c)
            if i % 100 == 0:
                print('Completed', i, flush=True)
    assert total == Counter(cases=2366, tests=175207, equalities=10435, cuts=153648)
    print('PASS', dict(total))


if __name__ == '__main__':
    main()
