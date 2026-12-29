"""The last 62 stage-7 rows. All secondary outputs are checked in order."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import subprocess as sp
from replay import ROOT, F, PLAN, SCAN, check_row, require


def classify(line):
    j, d, idx, row = line.split(' ', 3)
    j, d, idx = int(j), int(d), int(idx)
    n = check_row(row)
    domain, angles = row.split(' T ')
    g, *v = map(int, domain.split()[2:])
    t = list(map(int, angles.split()))
    pts = list(zip(v[::3], v[1::3], v[2::3]))

    def near(a, b, *ts):
        return (all(1024*max(abs(x-a*h), abs(y-b*h)) <= h for x,y,h in pts)
                and all(any(max(abs(l-u*(F//2)), abs(r-u*(F//2))) <= F//256 for u in ts)
                        for l,r in zip(t[::2], t[1::2])))

    if j == 0 and d == 7 and g <= 3*F:
        if near(3, 4, 29) and all(x >= 3*h and 7*x-y == 17*h for x,y,h in pts):
            return 'pairs34', n
        if near(3, 5, 31):
            return 'pairs35', n
    if d == 7 and g <= 4*F and ((j == 0 and near(4, 8, 3)) or (j == 1 and near(4, 8, 2, 4))):
        return 'chain', n
    return 'refine', n


def auxiliary(options, tmp, name):
    exe = Path(tmp)/name
    sp.run([*options, ROOT/(name+'.cpp'), '-o', exe], check=True)
    out = sp.check_output([exe], text=True)
    records = [tuple(map(int, l.split())) for l in out.splitlines()[1:]]
    require(all(r[-1] == 0 for r in records), name)
    if name == 'chain':
        expect = []
        for j,t in ((0,3), (1,2), (1,4)):
            for label in ([8] if j else [8,9]):
                expect.append((j,t,label,1 if label == 8 else -1,0))
                expect.extend((j,t,label,0,k) for k in (-1,1))
            expect.append((j,t,0,0,0))
        require([r[:-2] for r in records] == expect, records)
    else:
        expect = [(0,3,4,29,18,1,1)]
        expect += [(0,3,5,31,18,i,j) for i in (-1,1) for j in (-1,1)]
        require([r[:-2] for r in records] == expect, records)
    return out


def refine(item, exe):
    i, line = item
    j,d,idx,row = line.split(' ',3)
    key = tuple(map(int,(j,d,idx)))
    rows = [row]
    results = []
    for level in (8,9):
        if not rows:
            break
        scale,r,edge,cap,steps,gap,_ = PLAN[level]
        cmd = [exe, *map(str, (j,d,scale,r,edge,cap,steps,idx,0,gap)), 'resume']
        p = sp.run(cmd, input=''.join(s+'\n' for s in rows), text=True, capture_output=True)
        lines = p.stdout.splitlines()
        require(p.returncode in (0,1) and not p.stderr and lines, i, p.stderr)
        m = SCAN.fullmatch(lines[-1])
        require(m, i, lines[-1])
        nums = list(map(int,m.groups()))
        require(nums[:5] == [*key,1,len(rows)] and nums[-1] == len(lines)-1
                and p.returncode == int(nums[-1] > 0), i, nums)
        rows = lines[:-1]
        for s in rows:
            check_row(s)
        results.append(f'tail row {i} level {level} '+lines[-1].split(' cpu ')[0])
        results.extend(f'  {s}' for s in rows)
    require(not rows, 'unresolved', i, rows)
    return '\n'.join(results)


def finish(lines, options, tmp, exe, jobs):
    data = ''.join(s+'\n' for s in lines).encode('ascii')
    digest = sha256(data).hexdigest()
    require(digest == 'e2387e8580e3d3cedce5378929437876d877cd656f53987cd2364264fb8cea56', digest)
    print('tail7', digest)
    count, bands = Counter(), Counter()
    todo = []
    for i,line in enumerate(lines,1):
        tag,n = classify(line)
        count[tag] += 1
        bands[tag] += n
        if tag == 'refine':
            todo.append((i,line))
    require(count == {'pairs34':2, 'pairs35':46, 'chain':8, 'refine':6}, count)
    require(sum(bands.values()) == 68, bands)
    with ThreadPoolExecutor(jobs) as pool:
        proofs = [pool.submit(auxiliary, options, tmp, name) for name in ('pairs','chain')]
        tasks = [pool.submit(refine, item, exe) for item in todo]
        for proof in proofs:
            print(proof.result(), end='')
        for task in tasks:
            print(task.result())
    for tag in sorted(count):
        print(tag, count[tag], 'rows', bands[tag], 'bands open 0')
    print('tail verified 62 rows 68 bands open 0')
