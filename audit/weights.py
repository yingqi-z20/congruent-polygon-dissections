"""Arithmetic check of all tables, without importing geometric verifiers.

Run from anywhere. Write CSV to stdout. Denominators absent from headers
are transcribed from proof texts. Compressed supports have varying widths.
Zero entries include forbidden directions. Geometric legality is NOT inferred.
"""
import csv
import gzip
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
# (n,k): (denominator, columns, cell rows)
# Negative column count means that line indices follow the weights.
# Zero means only active directions have been stored.
SCHEMA = {
    (9,21):(201326592,0,348028), (9,24):(24576,18,10522),
    (9,30):(786432,0,74602), (10,24):(786432,20,44216),
    (14,18):(6597069766656,4,225165), (15,21):(103079215104,6,204100),
    (15,25):(3221225472,30,41699), (15,27):(3221225472,12,59128),
    (15,40):(49152,30,12933), (16,20):(26388279066624,-4,247403),
    (18,15):(6597069766656,18,205040), (18,21):(3145728,36,44632),
    (18,22):(6597069766656,4,668084), (20,18):(24739011624960,-8,281435),
    (20,25):(6597069766656,5,507272), (20,28):(13194139533312,8,282432),
    (21,56):(3145728,42,16245), (24,18):(1099511627776,-6,206466),
    (24,20):(68719476736,-8,84923), (24,22):(9070970929152,-6,353010),
    (24,28):(824633720832,0,337028), (24,30):(3221225472,6,62554),
    (30,16):(103079215104,6,161331), (30,18):(13194139533312,-6,130129),
    (30,21):(103079215104,6,179026), (30,22):(1030792151040000,12,330612),
    (30,25):(68719476736,-10,86309), (30,27):(103079215104,12,139279),
}
HEADERS = {(14,18), (18,15), (18,22), (20,25), (20,28)}


def totals(key, a, d):
    if key in {(9,21), (9,30)}:
        # These files omit indices. Only a combined total is available here.
        return sum(a) == 3*d
    if key in {(9,24), (15,25), (15,40), (18,15), (21,56)}:
        return all(sum(a[r::3]) == d for r in range(3))
    if key == (18,21):
        return all(sum(a[start+r:start+18:2]) == d
                   for start in (0,18) for r in (0,1))
    if key == (10,24):
        return all(a[j]+a[j+5]+a[10+(j-1)%5]+a[15+(j-1)%5] == d for j in range(5))
    return sum(a) == d


def audit(key, src):
    d, width, height = SCHEMA[key]
    if width < 0 or key in HEADERS:
        if int(next(src)) != d:
            raise ValueError((key, 'denominator'))
    count = zero = interior = unit = 0
    low, high = d, 0
    for count, line in enumerate(src, 1):
        a = list(map(int,line.split()))
        if width < 0:
            indices = a[-width:]
            if len(indices) < 3 or min(indices) < 1:
                raise ValueError((key, count, 'line indices'))
            a = a[:-width]
        if not a or (width and len(a) != abs(width)) or not totals(key,a,d):
            raise ValueError((key,count,'width or sum'))
        for v in a:
            if v == 0:
                zero += 1
            elif v == d:
                unit += 1
            elif 0 < v < d:
                interior += 1
                if v < low:
                    low = v
                if v > high:
                    high = v
            else:
                raise ValueError((key,count,'out of bounds'))
    if count != height or not interior:
        raise ValueError((key,'row count',count,height))
    return [*key, count, d, zero, interior, unit, low, high]


def main():
    out = csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['n','k','rows','denominator','stored_zero','interior',
                  'unit','min_interior_numerator','max_interior_numerator'])
    seen = set()
    with (ROOT/'baseline/proofs.csv').open(encoding='utf8',newline='') as f:
        for entry in csv.DictReader(f):
            if entry['kind'] != 'existence':
                continue
            key = int(entry['n']), int(entry['k'])
            if key in seen:
                raise ValueError(key)
            seen.add(key)
            path, = (ROOT/entry['directory']).glob('weights.txt*')
            with (gzip.open if path.suffix == '.gz' else open)(path,'rb') as stream:
                out.writerow(audit(key, stream))
    if seen != set(SCHEMA):
        raise ValueError('catalogue mismatch')


if __name__ == '__main__':
    main()
