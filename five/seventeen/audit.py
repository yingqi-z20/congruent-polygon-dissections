"""Audit the saved stage tables and coverage counts. Does not rerun geometric exclusions."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
from replay import ROOT, PLAN, check_row, require, vertices


def audit(path, direct, stop, grid=None):
    counts = defaultdict(int)
    sets = defaultdict(set)
    for line in (path/'forms.txt').read_text().splitlines():
        left, right = line.split(' Y ')
        j,d,i,m,*xs = map(int, left.split())
        require(xs == sorted(set(xs)) and xs[0]+xs[-1] == 2*m and i == counts[j,d], line)
        counts[j,d] += 1
        sets[j,d].add((tuple(xs), tuple(map(int,right.split()))))
    require(sets == vertices(direct), path, 'vertex sets')
    require(all(counts[k] == len(v) for k,v in sets.items()), path, 'duplicate chains')
    log = (path/'summary.txt').read_text().splitlines()
    require(len(log) > stop+1, path)
    if grid:
        require(not direct and stop == 7, 'grid needs mixed stage 7')
        comparison = (grid/'summary.txt').read_text().splitlines()
        require(len(comparison) == 11 and comparison[:9] == log[:9], 'different starting data')
        log = comparison
    print(path.name, 'groups', len(counts), 'chains', sum(counts.values()))
    prev = {}
    for level in range(10 if grid else stop+1):
        source = grid if level > stop else path
        cur = Counter()
        bands = Counter()
        summary = log[level+1].split()
        require(summary[:2] == [str(level),str(PLAN[level][0])], summary)
        data = (source/f'stage{level}.txt').read_bytes()
        require(sha256(data).hexdigest() == summary[-1], level, 'digest')
        for line in data.decode('ascii').splitlines():
            j,d,i,row = line.split(' ',3)
            key = (int(j),int(d),int(i))
            cur[key] += 1
            bands[key] += check_row(row)
        expect = {}
        if level == 0:
            expect = {(j,d,-1):0 for j,d in counts}
        elif level == 2:
            for (j,d,i),n in prev.items():
                require(i == -1, level)
                for k in range(counts[j,d]):
                    expect[j,d,k] = n
        else:
            expect = dict(prev)
        seen = set()
        totals = [0]*8
        for line in (source/f'group{level}.txt').read_text().splitlines()[1:]:
            j,d,i,*v = map(int, line.split())
            k = j,d,i
            require(k not in seen and len(v)==8 and min(v)>=0, level,k)
            require(expect[k] == v[0] and v[-2:] == [cur[k],bands[k]], level,k)
            seen.add(k)
            totals = [x+y for x,y in zip(totals,v)]
        require(seen == expect.keys() and cur.keys() <= seen, level, 'group coverage')
        batch = PLAN[level][-1]
        tasks = sum(max(1,(n+batch-1)//batch) for n in expect.values())
        require([tasks,*totals] == list(map(int,summary[2:-1])), level,summary)
        print('level',level,'tasks',tasks,'input',totals[0],'open',totals[-2],'bands',totals[-1],'digest ok')
        if not direct and level == 7:
            require(sum(cur.values()) == 3272 and sum(bands.values()) == 6092, 'mixed')
        prev = cur
    if direct:
        require(not prev, 'direct')
    else:
        primary = (path/'verified7.txt').read_bytes()
        require(primary == (path/'verified7-gcc.txt').read_bytes(), 'compiler logs differ')
        require(primary.endswith(b'verified stage7 3272 rows 6092 bands open 0\n'), 'final check')
        print('same final logs', sha256(primary).hexdigest())


def check_comparison(grid):
    """Check the original job schedule and match the saved rows to proven tests."""
    from check_reduction import ratio_match
    from finish import classify
    log = (grid/'summary.txt').read_text().splitlines()
    entries = iter((grid/'schedule.txt').read_text().splitlines())
    expected = {8: {'base':332, 'reduced':2928, 'line':12}, 9: {'full':1619}}
    for level in (8,9):
        n = int(log[level].split()[-3])
        require(next(entries).split() == [str(level), log[level].split()[-1], str(n)], 'schedule', level)
        start = 0
        versions = Counter()
        while start < n:
            row = next(entries).split()
            require(len(row) == 4 and list(map(int,row[:2])) == [level,start], level, row)
            end = int(row[2])
            require(start < end <= n, row)
            versions[row[3]] += end-start
            start = end
        require(versions == expected[level], level, versions)
        print('schedule', level, dict(versions))
    require(next(entries, None) is None, 'extra schedule entries')
    counts, bands = Counter(), Counter()
    for line in (grid/'stage9.txt').read_text().splitlines():
        j, d, _, row = line.split(' ', 3)
        domain, angles = row.split(' T ')
        g, *v = map(int, domain.split()[2:])
        points = list(zip(v[::3], v[1::3], v[2::3]))
        tag, n = classify(line)
        if ratio_match(int(j), int(d), g, points, list(map(int, angles.split()))):
            tag = 'ratio'
        require(tag != 'refine', 'unmatched grid record', line)
        counts[tag] += 1
        bands[tag] += n
    require(counts == {'ratio':298, 'pairs34':2, 'pairs35':68, 'chain':14}, counts)
    require(bands == {'ratio':430, 'pairs34':2, 'pairs35':68, 'chain':24}, bands)
    for tag in sorted(counts):
        print('grid match', tag, counts[tag], 'rows', bands[tag], 'bands')
    print('grid matched', sum(counts.values()), 'rows', sum(bands.values()), 'bands')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('directory', nargs='?', type=Path, default=ROOT.parents[1]/'复核记录/十七边形')
    p.add_argument('--grid', action='store_true', help='also check the separate diagnostic grid')
    a = p.parse_args()
    audit(a.directory/'direct', True, 4)
    grid = a.directory/'grid' if a.grid else None
    audit(a.directory/'mixed', False, 7, grid)
    if grid:
        check_comparison(grid)
