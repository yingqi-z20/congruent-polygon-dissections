"""Read the five-part archive and the published tables. Standard library only.
No proof compilation, search, numerical solver or geometry verifier is called.
"""
import csv
import hashlib
import json
import re
from collections import Counter
from pathlib import Path
from math import gcd

if not __debug__:
    raise RuntimeError('Keep Python assertions enabled.')
ROOT = Path(__file__).resolve().parents[1]


def rows(p, delimiter=','):
    with p.open(encoding='utf-8-sig', newline='') as f:
        return list(csv.DictReader(f, delimiter=delimiter))


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def seven():
    root = ROOT / 'heptagon5'
    c = root / 'checkpoint'
    manifest = c / 'sources.sha256'
    assert digest(manifest) == '47b6c4300d6826075886ea7b3bf71844204db64e70c076749f7f8690212bf5c0'
    inputs = {}
    for line in manifest.read_text().splitlines():
        sha, filename = line.split('  ')
        assert filename not in inputs and digest(root / 'formal' / filename) == sha, filename
        inputs[filename] = sha
    assert len(inputs) == 4511
    assert {str(p.relative_to(root / 'formal')) for p in (root / 'formal/Hepta').glob('*.lean')} == {
        name for name in inputs if name.startswith('Hepta/')}
    report = (root / 'logs/lean-audit.log').read_text().splitlines()
    goal = (c / 'final-goal.log').read_text().strip()
    assert len(set(report)) == len(report) == 665 and goal.splitlines()[-1] in report
    assert goal.endswith("'Hepta.not_five' depends on axioms: [propext, Classical.choice, Quot.sound]")
    assert 'Hepta.not_five : ¬Hepta.Five 7' in goal
    assert 'Hepta.not_five_of_dual Hepta.Offset.Dual.all_closed' in goal
    assert goal in (c / 'replay/primary/top-goal.log').read_text()
    assert goal in (c / 'replay/first-stage/goal/clean-goal.log').read_text()
    stage = c / 'replay/first-stage'
    inventory = (stage / 'files.sha256').read_text().splitlines()
    assert len(inventory) == len({x.split('  ')[1] for x in inventory}) == 49
    for record in inventory:
        h, path = record.split('  ')
        assert digest(stage / path) == h, path
    report = (stage / 'goal/full-compare.log').read_text()
    results = re.findall(r'manifest digest ([a-f0-9]{64}) files 22515 bytes (\d+)', report)
    assert len(results) == 2 and results[0] == results[1]
    assert 'Module count with divergent binaries 0' in report
    fresh = set()
    for path in [stage / 'fresh6.log', *sorted((stage / 'replay').glob('Hepta.Dual*Join.log'))]:
        body = path.read_text().strip()
        j = int(re.search(r'replaying Hepta\.Dual(\d+)Join with --fresh', body).group(1))
        assert body.endswith('exit 0') and j not in fresh
        fresh.add(j)
    assert fresh == {0, 1, 5, 6, 7, 8, 13, 14, 20}
    top = (stage / 'replay/Hepta.DualAll.log').read_text().strip()
    assert 'replaying Hepta.DualAll' in top and top.endswith('exit 0') and '--fresh' not in top
    print('7  archived Linux files 49  identical product hashes 22515  extra fresh sectors', sorted(fresh))
    full = c / 'replay/linux'
    completed = {}
    for line in (full/'files.sha256').read_text().splitlines():
        h, name = line.split('  ')
        assert name not in completed and digest(full/name) == h, name
        completed[name] = h
    assert len(completed) == 65
    for record in inventory:
        h, name = record.split('  ')
        assert completed[name] == h, name
    assert {str(f.relative_to(full)) for f in full.rglob('*') if f.is_file()} == set(completed) | {'files.sha256'}
    for i in range(22):
        name = 'fresh6.log' if i == 6 else f'replay/Hepta.Dual{i:02d}Join.log'
        log = (full/name).read_text().strip()
        assert f'replaying Hepta.Dual{i:02d}Join with --fresh' in log and log.endswith('exit 0')
    log = (full/'freshOffGoal.log').read_text().strip()
    assert 'replaying Hepta.OffGoal with --fresh' in log and log.endswith('exit 0')
    assert (full/'replay/Hepta.DualAll.log').read_text().strip() == top
    assert 'Fresh kernel replay of the abstracted implication succeeded' in (full/'goal/clean-join.log').read_text()
    print('7  final Linux files 65 including all 49 earlier files, fresh base + 22 sectors, ordinary top, fresh join')
    planned = rows(c / 'dual/counts.csv')
    actual = rows(c / 'replay/leaf-apple.log')
    total = planned.pop()
    assert total['sector'] == 'all' and int(total['leaves']) == 1639534
    assert len(planned) == len(actual) == 22
    for i, (a, b) in enumerate(zip(planned, actual)):
        assert int(a['sector']) == i and all(b[k] == v for k, v in a.items())
    assert sum(int(x['leaves']) for x in actual) == 1639534
    print('7  sources 4511  axiom queries 665  sector inventories 22  terminal cases 1639534')


def eleven():
    root = ROOT / 'five'
    trace = rows(root / 'positive/logs/trace.tsv', '\t')
    regions = rows(root / 'mixed/未决区域.csv')
    assert len(trace) == len(regions) == 1548
    for key, size, intervals in [('04', 588, 1097), ('13', 960, 1733)]:
        source = (root / f'mixed/logs/{key}.txt').read_bytes().splitlines(keepends=True)
        data = [line for line in source if line.startswith(b'open ')]
        results = [r for r in trace if r['pair'] == key]
        view = [r for r in regions if r['m'] + r['d'] == key]
        assert len(results) == len(view) == len(data) == size
        assert sum(r['t 闭区间'].count('[') for r in view) == intervals
        for i, (line, result, row) in enumerate(zip(data, results, view), 1):
            assert str(i) == result['row'] == row['原记录行号']
            assert result['sha256'] == hashlib.sha256(line).hexdigest(), (key, i)
            assert result['open'] == '0'
        print('11 group', key, 'rows', size, 'direction intervals', intervals,
              'budget deferrals', sum(int(r['over']) for r in results), 'open 0')
    assert (root / 'positive/logs/integer.txt').read_text().splitlines()[-1] == 'near 11 open 0'


def thirteen():
    root = ROOT / '复核记录/十三边形'
    pattern = r'^n=13 h=(\d+) step=(\d+) beta=(\d+) v=(\d+)/16 boxes=(\d+) '
    logs = (ROOT / 'five/thirteen/logs/ap.txt').read_text().splitlines()
    ap = rows(root / 'trees/ap/bands.tsv', '\t')
    expected = {(h, s, b, j) for h in range(9, 39, 3) for s in range(1, h // 2 + 1)
                if gcd(s, h) == 1 for b in (0, 1) if b == 0 or h % 6 == 0 for j in range(16)}
    assert len(logs) == len(ap) == len(expected) == 1120
    raw = [tuple(map(int, re.match(pattern, line).groups())) for line in logs]
    assert {item[:4] for item in raw} == expected
    readout = {}
    for row in ap:
        key = tuple(int(row[k]) for k in ['h', 'step', 'beta', 'band'])
        assert key not in readout
        readout[key] = int(row['leaves'])
        assert sum(int(row[t]) for t in ('step_cut','tree_cut','vertex_cut','corner_cut')) == readout[key]
    assert readout == {x[:4]: x[4] for x in raw}
    assert sum(readout.values()) == 259760564
    assert sum(int(row['corner_cut']) for row in ap) == 49781
    print('13 arithmetic progressions 70  bands 1120  leaves 259760564  directional cuts 49781')
    def bands(file, regex):
        entries = re.findall(regex, (root / file).read_text(), re.MULTILINE)
        result = {int(i): int(x) for i, x in entries}
        assert len(entries) == len(result)
        return result

    h3 = bands('fixed/h3.txt', r'^n=13 v=(\d+)/16 boxes (\d+) ')
    assert h3 == bands('trees/h3/summary.txt', r'^band (\d+) leaves (\d+) ')
    assert set(h3) == set(range(16)) and sum(h3.values()) == 2252087
    offset = rows(root / 'trees/offset/bands.tsv', '\t')
    assert len(offset) == 128
    counts = [sum(readout.values()), sum(h3.values())]
    for b, n in enumerate((20609308, 128922141)):
        rec = bands(f'fixed/offset{b}.txt',
                    fr'^n=13 beta={b} a=(\d+)/64 leaves=(\d+) made=\d+ unresolved=0 ')
        assert set(rec) == set(range(64)) and sum(rec.values()) == n
        assert rec == {int(r['band']): int(r['leaves']) for r in offset if int(r['beta']) == b}
        counts.append(n)
    assert sum(counts) == 411544100
    print('13 AP, H3 and two offset branches', counts, 'total leaves', sum(counts))
    m = root / 'mixed'
    forms = [tuple(map(int, line.split()[:3])) for line in (m / 'forms.txt').read_text().splitlines()]
    assert len(set(forms)) == len(forms) == 188 and len({q[:2] for q in forms}) == 30
    assert (root / 'darwin.txt').read_bytes() == (m / 'summary.txt').read_bytes()
    assert (root / 'trees/darwin.log').read_text().strip().endswith('tree verifier reports match the reference tables')
    history = (m / 'summary.txt').read_text().splitlines()
    mac = (root / 'darwin.log').read_text().splitlines()
    assert mac[-1] == history[-1]
    assert [s.split()[1:-2] for s in mac if s.startswith('result ')] == [s.split()[:-1] for s in history[1:9]]
    print('13  macOS mixed summary matches Linux. Tree comparison logged.')
    assert len(history) == 10
    previous = Counter()
    for i, line in enumerate(history[1:-1]):
        info = dict(zip(history[0].split(), line.split(), strict=True))
        path = m / f'stage{i}.txt'
        assert int(info['level']) == i and digest(path) == info['sha256']
        counts = Counter(tuple(map(int, r.split()[:3])) for r in path.read_text().splitlines())
        group = (m / f'group{i}.txt').read_text().splitlines()
        inbound, outbound = {}, {}
        for record in group[1:]:
            j, d, idx, incoming, *_, remaining, bands = map(int, record.split())
            key = (j, d, idx)
            assert key not in inbound
            inbound[key], outbound[key] = incoming, remaining
        assert Counter(outbound) == counts
        assert sum(counts.values()) == int(info['open'])
        assert sum(inbound.values()) == int(info['input'])
        if i == 2:
            assert all(key in forms for key in inbound)
            assert Counter(inbound) == Counter({q: previous[q[:2]+(-1,)] for q in forms})
        elif i:
            assert Counter(inbound) == previous
        else:
            assert set(inbound) == {q[:2]+(-1,) for q in forms}
        print('13 stage', i, 'inputs', info['input'], 'deferred tests', info['over'], 'remaining', info['open'])
        previous = counts
    assert not previous and history[-1].endswith(' open 0')


def tables():
    data = rows(ROOT / '题表.csv')
    pending = rows(ROOT / '待解.csv')
    assert len(data) == 843 and len(pending) == 505
    assert [r for r in data if r['起始表'] == '未定' and r['项目状态'].startswith('未解')] == pending
    assert {r['边数 n'] for r in data if r['项目状态'] == '不可能性证明稿'} == {'11','13','17'}
    assert [(r['边数 n'],r['份数 k']) for r in data if r['项目状态']=='Lean 已证明不可分'] == [('7','5')]
    assert [(r['边数 n'],r['份数 k']) for r in data if r['项目状态']=='Lean 已证明可分'] == [('9','24')]
    case = [r for r in pending if (r['边数 n'],r['份数 k']) == ('19','5')]
    assert len(case) == 1 and case[0]['项目状态'] == '未解有记录' and case[0]['入口'] == 'five/十九边形.md'
    assert sum(int(r['边数 n']) in (7,11,13,17,19,23,29) and 4 < int(r['份数 k']) < int(r['边数 n'])
               for r in pending) == 80
    html = (ROOT / '题表.html').read_text()
    in_page = json.loads(re.search('const rows = (.*);', html).group(1))
    assert [[str(x) for x in line] for line in in_page] == [list(r.values()) for r in data]
    for r in data:
        for s in [r['入口'], *r['补充文件'].split(' | ')]:
            if s:
                assert (ROOT / s).is_file(), s
    page = (ROOT / 'concrete/sector_examples/index.html').read_text()
    cases = json.loads(re.search('id="certificates" type="application/json">(.*?)</script>', page, re.S).group(1))
    expected = {(2*d,3*d) for d in range(3,16,2)} | {(6*a,10*a) for a in range(1,6)}
    assert len(cases) == 12 and {(x['n'],x['k']) for x in cases} == expected
    assert all(len(x['G']) == x['k'] and len(x['Q']) == (4 if x['R']==3 else 270) for x in cases)
    assert not expected & {(int(r['边数 n']),int(r['份数 k'])) for r in data
                           if r['项目状态'] in ('精确坐标','Lean 已证明可分','存在性证明稿')}
    print('Tables match. 840 baseline cells + 3 extras. 505 pending. 12 separate illustrations.')


if __name__ == '__main__':
    seven()
    eleven()
    thirteen()
    from seventeen_records import main as seventeen
    seventeen()
    tables()
