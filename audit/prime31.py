"""Independent ledger for p=23,29. No imports from the search code.

Reconstruct exact covers and contact data from the stated geometric
restrictions, including optional contacts. Check the mixed counts against
the actual files, rather than just the totals quoted in the manuscripts.
This does not verify the proof of the restrictions or search predicates.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1] / '复核记录'
SCALE = 1 << 20


def need(condition, *details):
    if not condition:
        raise ValueError(details)


def partition(label, values):
    end = 0
    for i, d in sorted(values, key=lambda v: Q(*v)):
        need(d > 0 and end == Q(i, d), label, end, i, d)
        end = Q(i+1, d)
    need(end == 1, label, end)


def covers(p, root):
    for alternative in range(1 if p == 23 else 2):
        files = [root/'三阶格点.txt'] if p == 23 else [
            root/'三阶十三段.txt', *(root/'裁剪分带'/f'{i}.txt' for i in range(16, 48)),
            *([root/'裁剪十五段.txt', root/'裁剪分带/255.txt'] if alternative
              else [root/'三阶末段.txt'])]
        data, total = [], 0
        for f in files:
            lines = f.read_text().splitlines()
            need(len(lines) % 2 == 0, f)
            for header, row in zip(lines[::2], lines[1::2]):
                match = re.fullmatch(rf'n={p} v=(\d+)/(\d+) boxes (\d+) +certificates (\d+) +cpu [0-9.]+', header)
                need(match, header)
                i, d, boxes, cert = map(int, match.groups())
                need(boxes and cert and sum(int(x) for x in re.findall(r':(\d+)/', row)) == cert, row)
                data.append((i, d))
                total += boxes
        partition('third', data)
        print(p, 'order 3', len(data), 'bands', total, 'leaves')

    # Representatives of units modulo h up to sign. Both orientations
    # for even h, one for odd h. Reconstruct the partition from endpoints.
    expected = {(h, min(s, h-s), b) for h in range(9, 3*p) if h % 3 == 0
                for s in range(1, h) if gcd(s, h) == 1 for b in (0, 1) if not b or not h % 2}
    ap = defaultdict(list)
    total, special = 0, []
    for line in (root/'等差角.txt').read_text().splitlines():
        m = re.fullmatch(rf'n={p} h=(\d+) step=(\d+) beta=(\d+) v=(\d+)/(\d+) (.*)', line)
        need(m, line)
        h, s, b, i, d = map(int, m.groups()[:5])
        ap[h, s, b].append((i, d))
        if m[6] == 'three':
            special.append((h,s,b,i,d))
        else:
            head, n, *rest = m[6].split()
            amount = int(head.removeprefix('boxes='))
            certs = int(n.removeprefix('certificates='))
            need(amount > 0 and certs > 0 and sum(int(t.split(':')[1].split('/')[0]) for t in rest) == certs, line)
            total += amount
    need(ap.keys() == expected and special == ([(75,31,0,123,256)] if p == 29 else []), p, special)
    for k, pairs in ap.items():
        partition(k, pairs)
    print(p, 'AP', len(ap), 'groups', sum(map(len, ap.values())), 'bands', total, 'leaves', len(special), 'analytic')
    offset = (root/'六阶实位移.txt').read_text()
    if p == 29:
        def drop_cpu(s):
            return re.sub(r' cpu [0-9.]+\n', '\n', s)
        need(drop_cpu(offset) == drop_cpu((root/'replay/offset.txt').read_text()), 'offset replay')
    for b in (0,1):
        hits = re.findall(rf'^n={p} beta={b} a=(\d+)/(\d+) leaves=(\d+) made=\d+ unresolved=0 cpu [0-9.]+$', offset, re.M)
        vals = [tuple(map(int, v)) for v in hits]
        partition(b, [(i, d) for i,d,_ in vals])
        need(all(n > 0 for _,_,n in vals), b)
        print(p, 'offset', b, len(vals), 'bands', sum(x[2] for x in vals), 'leaves')
    need(len(offset.splitlines()) == 3*(797 if p == 23 else 768), 'record lines')


def contacts(p, root):
    # Fix the two extremes first. Choose arbitrary holes between them.
    sets = defaultdict(list)
    for e in [0,1]:
        labels = range(e, p+e, 2)
        for d in range((p-1)//2):
            for low in range(e+2, 2*p-e-2*d, 2):
                high = low+2*d
                if low > p+1-e or high < p-1+e:
                    continue
                inside = range(low+2, high, 2)
                for count in range(len(inside)+1):
                    for middle in combinations(inside, count):
                        x = {low, high, *middle}
                        y = {j for j in labels if j not in x and 2*p-j not in x}
                        j = max(y)
                        if j <= (19 if p == 23 else 24-3*e):
                            need(d >= (p-3)//2-j//2, d, j)
                            sets[j,d,low+d].append((x,y))
    table = set()
    for (j,d,ell), choices in sets.items():
        if p == 23:
            for x,y in choices:
                table.add((j,d,ell,*sorted(x),'Y',*sorted(y)))
        else:
            xx, yy = zip(*choices)
            must = set.intersection(*xx)
            full = set.intersection(*yy)
            union = set.union(*xx)
            options = []
            for i in range(j%2, p+j%2, 2):
                pair = {i, 2*p-i}
                if i not in full and pair.isdisjoint(must):
                    possible = pair & union
                    options.extend([i, int(any(i in y for y in yy)), len(possible), *sorted(possible)])
            table.add((j,d,ell,*sorted(must),'Y',*sorted(full),'C',*options))
    raw = (root/'mixed/forms.txt').read_bytes()
    index = {}
    for line in raw.decode().splitlines():
        j,d,k,*v = [int(t) if t.isdigit() else t for t in line.split()]
        table.remove((j,d,*v))
        need((j,d,k) not in index, line)
        index[j,d,k] = v[0]
    need(not table, 'missing contacts', len(table))
    print(p, 'contacts', sum(map(len, sets.values())), 'sets', len(index), 'records',
          len({key[:2] for key in index}), 'groups')
    return raw,index


def mixed(p, root):
    forms, index = contacts(p, root)
    stages = (['mixed']*5 + 'endpoints axis deep strong edge reach fine narrow priced sheared integrated finale'.split()
              if p == 23 else ['mixed']*2 + 'filter strong joint front front depth images angle wind span conflict ratio fine transfer weight quarter charts'.split())
    replay = (root/'replay/summary.txt').read_text().splitlines()
    current = {(j,d,-1): 0 for j,d,_ in index}
    for level, sub in enumerate(stages):
        folder = root/sub
        need((folder/'forms.txt').read_bytes() == forms, sub)
        if level == 2:
            current = {(j,d,k): current[j,d,-1] for j,d,k in index if (j,d,-1) in current}
        line = next(r for r in (folder/'summary.txt').read_text().splitlines() if r.startswith(f'{level} '))
        need(line in replay, sub, level)
        if level and stages[level-1] != sub:
            need((folder/'input.txt').read_text().strip() == previous, sub)
        previous = line
        raw = (folder/f'stage{level}.txt').read_bytes()
        need(sha256(raw).hexdigest() == line.split()[-1], level)
        rows, bands = Counter(), Counter()
        for record in raw.splitlines():
            face,t = record.split(b' T ')
            key, nums = face.split(b' open ')
            k = tuple(map(int, key.split()))
            dim, height, *v = map(int, nums.split())
            need(k in current and 0 < height <= p*SCALE and len(v)%3 == 0 and dim == min(2,len(v)//3-1), record)
            for a,b,c in zip(v[::3],v[1::3],v[2::3]):
                need(c > 0 and 0 <= a <= b and a+b <= p*c, record)
            angles = list(map(int, t.split()))
            need(angles and len(angles)%2 == 0 and angles == sorted(set(angles))
                 and 0 <= angles[0] < angles[-1] <= p*SCALE, record)
            rows[k] += 1
            bands[k] += len(angles)//2
        sums = [0]*8
        for entry in (folder/f'group{level}.txt').read_text().splitlines()[1:]:
            j,d,k,*counts = map(int,entry.split())
            key = (j,d,k)
            need(len(counts) == 8 and min(counts) >= 0 and counts[0] == current.pop(key)
                 and counts[-2:] == [rows[key], bands[key]], level, entry)
            sums = [x+y for x,y in zip(sums, counts)]
        need(not current and sums == list(map(int,line.split()[3:-1])), level,sums)
        current = dict(rows)
        print(p, 'stage', level, 'in', sums[0], 'budget hits', sums[5], 'out', *sums[-2:])
    need(not current, p, 'unfinished')


if __name__ == '__main__':
    for n, folder in [(23,'二十三边形'),(29,'二十九边形')]:
        covers(n, ROOT/folder)
        mixed(n, ROOT/folder)
