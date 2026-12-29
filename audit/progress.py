"""Check coverage of the last 19-gon partition from exact vertex coordinates.

No imports from either the search or the replay. This verifies the routing
of closed bands on relative interiors, not the validity of earlier stages.
Also check the 29-gon order-three band inventory and certificate counts.
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path

SOURCE = Path(__file__).resolve().parents[1]/'复核记录/十九边形/drift/stage11.txt'
UNIT = 2**20


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def route(j, d, g, vertices, t0, t1):
    if j == 9:
        return 'axis'
    if j not in (0, 1) or d != 8 or g > 4:
        return 'return'

    # A weak affine constraint on every vertex is strict throughout
    # the relative interior iff it is strict at the vertex average.
    def positive(f):
        values = [f(a, b) for a, b in vertices]
        return min(values) >= 0 and sum(values) > 0

    def box(a0, b0, n):
        return max(max(abs(a-a0), abs(b-b0)) for a, b in vertices) <= Q(1, n)

    def phase(l, r):
        # An integer turn must place both endpoints in the SAME interval.
        from math import ceil, floor
        return ceil((l-t0)/19) <= floor((r-t1)/19)

    def centered(t, n):
        return phase(Q(t, 2)-Q(1, n), Q(t, 2)+Q(1, n))

    if (box(3, 7, 128) and positive(lambda a, b: a-3) and positive(lambda a, b: b-7)
            and (centered(j, 128) or centered(-j, 128))):
        return 'price'
    if j == 1 and box(4, 8, 1024):
        if (phase(Q(-20, 32), Q(40, 32)) or phase(Q(40, 32), Q(44, 32))
                or (positive(lambda a, b: 2*a-b) and phase(Q(44, 32), Q(49, 32)))):
            return 'stride'
        # A band straddling a threshold is split at that threshold.
        if phase(Q(-20, 32), Q(44, 32)) or (
                positive(lambda a, b: 2*a-b) and phase(Q(-20, 32), Q(49, 32))):
            return 'stride'
    options = {0: [(1, 7, 0), (3, 6, 34), (3, 6, 36)],
               1: [(3, 6, 35), (4, 8, 3), (7, 8, 19)]}
    for a, b, t in options[j]:
        if a == 1 and (not positive(lambda x, y: x-1) or any(y != 7*x for x, y in vertices)):
            continue
        if box(a, b, 2048) and centered(t, 1024 if t == 3 else 2048):
            return 'tangent'
    return 'return'


def third():
    import re
    root = SOURCE.parents[2]/'二十九边形'
    seen = set()
    parts = root/'裁剪分带'
    for files, den, expected in [
            ([root/'三阶十三段.txt'], 16, (13, 555776665, 440647)),
            ([parts/f'{n}.txt' for n in range(16, 32)], 256, (16, 120522651, 371160)),
            ([parts/f'{n}.txt' for n in range(32, 48)], 256, (16, 105844860, 313565)),
            ([root/'裁剪十五段.txt'], 256, (15, 25567912, 7191))]:
        total = boxes = certs = 0
        for file in files:
            lines = file.read_text().splitlines()
            require(len(lines) % 2 == 0 and lines, file)
            for header, detail in zip(lines[::2], lines[1::2]):
                m = re.fullmatch(r'n=29 v=(\d+)/(\d+) boxes (\d+)  certificates (\d+)  cpu [\d.]+', header)
                require(m, file)
                j, d, n, c = map(int, m.groups())
                require(d == den and 0 <= j < d and n > 0 and c > 0, header)
                require(re.fullmatch(r'( \d+:\d+/\d+)+', detail), detail)
                count = [tuple(map(int, z)) for z in re.findall(r'(\d+):(\d+)/(\d+)', detail)]
                require(sum(h for _, h, _ in count) == c and all(h <= a for _, h, a in count), header)
                require(len({i for i, _, _ in count}) == len(count), header)
                pieces = set(range(256*j//d, 256*(j+1)//d))
                require(not pieces & seen, header)
                seen.update(pieces)
                boxes += n
                certs += c
                total += 1
        require((total, boxes, certs) == expected, (total, boxes, certs))
        print('29 order-three', den, total, 'rows', boxes, 'leaves', certs, 'certificates')
    require(seen == set(range(255)), seen)
    print('29 archived segments 0..254 of 256, interval [255/256, 1] not checked')


def inventories():
    """Correlate both sets of results. Does not itself rerun the geometry."""
    import ast
    import re
    here = Path(__file__).resolve().parent
    root = here.parent/'复核记录/续研'
    positive = (here/'progress-positive.log').read_text()
    alt = (root/'交叉复算.log').read_text()
    expected = {(10,16):927973, (10,18):629283, (10,28):1681907, (15,16):574363, (30,26):3278205}
    observed = {}
    sections = re.split(r'(?=^\(\d+, \d+\) 有限证书)', positive, flags=re.M)
    for section in filter(None, sections):
        key = ast.literal_eval(section.split(' 有限证书')[0])
        vertices, cells, counts = re.search(r'顶点 (\d+) 凸室 (\d+).*?(\{.+\})', section).groups()
        require(key not in observed, key)
        observed[key] = int(cells)
        m = ast.literal_eval(counts)
        require(f"vertices {vertices} cells {cells} marked {m['marked']}" in alt, key)
        for domain in ['源', '合法域', '目标']:
            require(f'{domain} 未抵消记录 0\n' in section, domain)
        bad = m.get('negative', 0)+m.get('zero', 0)
        if bad:
            fixes = ast.literal_eval(re.search(r'闭走长度及条数 (.+)', section)[1])
            require(sum(n for _, n in fixes) == bad and all(d % 2 == 0 for d, _ in fixes), key)
            steps = sum(d*n for d, n in fixes)
            require(f'legal steps {steps} debits {steps//2} ' in alt, key)
            upper, lower = map(int, re.search(r'最大扣权分子上界 (\d+) 扣权前分子下界 (\d+)', section).groups())
            ceiling, bank = map(int, re.search(rf'legal steps {steps} [^\n]*\n.*debit upper bound (\d+) < (\d+)', alt).groups())
            require(max(upper, ceiling) < bank < lower, key)
            print('closed walks', key, bad, 'steps', steps, 'min remaining numerator', lower-max(upper, ceiling))
    require(observed == expected, observed)
    for label in ('source', 'legal set', 'target'):
        require(alt.count(f'{label} remaining flags 0\n') == 5, label)
    print('positive cases', len(observed), 'cells', sum(observed.values()))

    keys = set()
    for name, count, total, pending in [('完整',109,27749948,0), ('未定',8,8053656,2741)]:
        data = (root/f'两列{name}.log').read_text()
        rows = re.findall(r'^([01]{5}[+-]{5}) nodes (\d+) pending (\d+) ', data, re.M)
        require(len(rows) == count and sum(int(n) for _, n, _ in rows) == total, name)
        require(sum(int(t) for _, _, t in rows) == pending, name)
        for key, _, t in rows:
            require(key not in keys and bool(int(t)) == bool(pending), key)
            keys.add(key)
        print('octagon', count, 'trees', total, 'nodes', pending, 'pending leaves')
    files = (here/'supplemental-files.sha256').read_text().splitlines()
    require(len(files) == 122 and keys == {Path(f).name.split('.')[0] for f in files if f.endswith('.cert.xz')}, 'trees')

    def stats(p):
        lines = re.sub(r'  cpu [\d.]+', '', p.read_text()).splitlines()
        require(len(lines) == 30, p)
        return list(zip(lines[::2], lines[1::2]))
    original = stats(SOURCE.parents[2]/'二十九边形/裁剪十五段.txt')
    require(original == stats(here/'progress-29-gcc.txt'), 'GCC')
    check = stats(here/'progress-29-clang.txt')
    different = [i+240 for i, row in enumerate(check) if row != original[i]]
    require(different == [240, 242], different)
    print('29 cropped bands 240..254, GCC counts identical, Clang changes', different)


def upstream(svg):
    import csv
    from hashlib import sha1
    from xml.etree import ElementTree
    raw = Path(svg).read_bytes()
    blob = sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
    require(blob == '73016568dca0075764be05296611c002c91f7551', blob)
    cells = {}
    for node in ElementTree.fromstring(raw).iter():
        if 'data-n' not in node.attrib or 'data-k' not in node.attrib:
            continue
        key = int(node.attrib['data-n']), int(node.attrib['data-k'])
        href = node.attrib.get('{http://www.w3.org/1999/xlink}href', node.attrib.get('href'))
        require(key not in cells and href.startswith('#case-'), key)
        cells[key] = href[6:]
    require(len(cells) == 900, len(cells))
    with (SOURCE.parents[3]/'待解.csv').open(encoding='utf-8-sig', newline='') as f:
        pending = {(int(r['边数 n']), int(r['份数 k'])) for r in csv.DictReader(f)}
    plus = {k for k in pending if cells[k] == 'plus'}
    require(len(pending) == 505 and plus == {(12,15),(12,21),(12,27)}, plus)
    require(all(cells[k] == 'unknown' for k in pending - plus), 'pending')
    require(all(cells[k] == 'unknown' for k in [(10,16),(10,18),(10,28),(15,16),(30,26)]), 'positive')
    print('upstream SVG', blob, 'externally marked plus among pending', sorted(plus))


def main():
    data = SOURCE.read_bytes()
    require(sha256(data).hexdigest() == 'ac00e8778d39d8b64f441bfe5fd06a3cbfaeb108e55bcb76c51fc1af91283c5f', SOURCE)
    parts, bands, tail = Counter(), Counter(), Counter()
    rows = data.decode().splitlines()
    require(len(rows) == len(set(rows)) == 435, 'rows')
    for line in rows:
        raw, angles = line.split(' T ')
        key, face = raw.split(' open ')
        j, d, index = map(int, key.split())
        dim, upper, *v = map(int, face.split())
        require(0 < upper <= 19*UNIT and len(v) % 3 == 0 and dim == min(2, len(v)//3-1), raw)
        vs = []
        for x, y, z in zip(v[::3], v[1::3], v[2::3]):
            require(z > 0 and 0 <= x <= y and x+y <= 19*z, raw)
            vs.append((Q(x, z), Q(y, z)))
        ts = [Q(int(t), UNIT) for t in angles.split()]
        require(ts and len(ts) % 2 == 0 and ts == sorted(set(ts)) and 0 <= ts[0] < ts[-1] <= 19, angles)
        groups = set()
        for l, r in zip(ts[::2], ts[1::2]):
            result = route(j, d, Q(upper, UNIT), vs, l, r)
            bands[result] += 1
            groups.add(result)
            if result in ('return', 'axis'):
                tail[j, d, index] += 1
        parts.update(groups)
    actual = {k: (parts[k], bands[k]) for k in sorted(bands)}
    require(actual == dict(price=(108, 206), stride=(12, 24), tangent=(216, 278),
                           axis=(96, 96), **{'return': (13, 13)}), actual)
    require(tail == {(9,5,0):48, (9,5,2):48, (1,8,0):2, (1,8,1):2, (2,7,0):5, (2,7,1):4}, tail)
    print('Stage 11:', len(rows), 'rows', sum(parts.values()), 'row parts', sum(bands.values()), 'bands')
    for k, pair in actual.items():
        print(k, *pair)
    print('Axis and return:', sorted(tail.items()))


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--svg', help='Pinned upstream table, see PRIOR-ART.md')
    args = parser.parse_args()
    main()
    third()
    inventories()
    if args.svg:
        upstream(args.svg)
