"""Discharge each interval of the final 19-gon mixed checkpoint."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
from replay import F, FINAL, PERIOD, ROOT, SCAN, check_forms, checkpoint, require

TANGENT = [(0,1,7,0,5,2048,2048), (0,3,6,34,4,2048,2048),
           (0,3,6,36,5,2048,2048), (1,3,6,35,3,2048,2048),
           (1,4,8,3,3,2048,1024), (1,7,8,19,3,2048,2048)]


def classify(j, d, g, vs, l, r):
    if j in (0, 1) and d == 8 and g <= 4*F:
        def near(a, b, n):
            return all(n*max(abs(x-a*h), abs(y-b*h)) <= h for x,y,h in vs)
        def phase(t, m):
            return any(m*max(abs(l-z), abs(r-z)) <= F
                       for z in (t*F//2+i*PERIOD for i in (-1, 0, 1)))

        if (near(3, 7, 128) and all(x >= 3*h and y >= 7*h for x,y,h in vs)
                and any(x > 3*h for x,y,h in vs) and any(y > 7*h for x,y,h in vs)
                and any(phase(t, 128) for t in (-j, j))):
            return 'price'
        if j == 1 and near(4, 8, 1024):
            positive = all(2*x >= y for x,y,h in vs) and any(2*x > y for x,y,h in vs)
            if any(-20*F <= 32*(l+z) and 32*(r+z) <= (49 if positive else 44)*F
                   for z in (-PERIOD, 0)):
                return 'stride'
        for J, a, b, t, _, n, m in TANGENT:
            if j != J or not near(a, b, n) or not phase(t, m):
                continue
            if a == 1 and not (all(x >= h and y == 7*x for x,y,h in vs)
                               and any(x > h for x,y,h in vs)):
                continue
            return 'tangent'
    if j == 9:
        return 'axis'
    return 'return'


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('source', type=Path)
    p.add_argument('--jobs', type=int, default=3)
    p.add_argument('--cxx', default='c++')
    p.add_argument('--fast', action='store_true', help='omit UBSan')
    args = p.parse_args()
    digest = sha256(args.source.read_bytes()).hexdigest()
    require(args.source.name == 'stage11.txt' and digest == FINAL and __debug__, digest)
    print('stage11', digest, flush=True)
    for name in ('constants.py', 'local_prices.py'):
        sp.run([sys.executable, '-B', ROOT/name], check=True)
    with TemporaryDirectory(prefix='p19-verify-') as tmp:
        out = Path(tmp)
        opts = [args.cxx, '-O3', '-std=c++17', '-Wall', '-Wextra',
                '-ffp-contract=off', '-D_GLIBCXX_ASSERTIONS']
        if not args.fast:
            opts += ['-fsanitize=undefined', '-fno-sanitize-recover=all']
        def build(k):
            sp.run([*opts, ROOT/(k+'.cpp'), '-o', out/k], check=True)
        with ThreadPoolExecutor(args.jobs) as pool:
            list(pool.map(build, ['stride','tangent','axis','return']))
            counts = check_forms(out/'axis',out,False)
            require(sp.check_output([out/'return', 'forms']) == (out/'forms.txt').read_bytes(),
                    'inconsistent forms')
            first, data = checkpoint(args.source,counts,out)
            require(first == 12, first)
            for name in ('stride','tangent'):
                report = sp.check_output([out/name], text=True)
                rows = [tuple(map(int, line.split())) for line in report.splitlines()[1:]]
                require(rows and all(r[-1] == 0 for r in rows), name)
                if name == 'tangent':
                    require([r[:7] for r in rows] == TANGENT, name)
                else:
                    require([r[:5] for r in rows] ==
                            [(l, h, k, a, u) for l,h,k in ((-20,40,4),(40,44,8),(44,49,4))
                             for a,u in ([(0,0),(11,-1)] + ([(11,1)] if l < 44 else []) + [(11,0)])],
                            name)
                print(report, end='', flush=True)
            districts = defaultdict(list)
            nr, nb = Counter(), Counter()
            for (j,d,idx), records in sorted(data.items()):
                for s in records:
                    u,t = s.split(' T ')
                    g,*v = map(int,u.split()[2:])
                    vs = list(zip(v[::3],v[1::3],v[2::3]))
                    w = list(map(int,t.split()))
                    pieces = defaultdict(list)
                    for l,r in zip(w[::2],w[1::2]):
                        name = classify(j,d,g,vs,l,r)
                        pieces[name] += [l,r]
                        nb[name] += 1
                    for name, subset in pieces.items():
                        nr[name] += 1
                        if name in ('axis','return'):
                            districts[name,j,d,idx].append(u+' T '+' '.join(map(str,subset)))
            def sweep(key):
                name,j,d,idx = key
                rows = districts[key]
                opts = (6,4,220,900) if name == 'axis' else (4,4,1200,4000)
                cmd = [out/name, *map(str,(j,d,4096,*opts,idx,0,14)), 'resume']
                proc = sp.run(cmd,input=''.join(row+'\n' for row in rows),
                              text=True,capture_output=True)
                m = SCAN.fullmatch(proc.stdout.strip())
                require(proc.returncode == 0 and not proc.stderr and m,
                        key,proc.stderr[:250],proc.stdout[:600])
                n = list(map(int,m.groups()))
                require(n[:5] == [j,d,idx,1,len(rows)] and n[-1] == 0,key,n)
                return [*key,*n[4:]]
            print('test J d idx rows domains trials nodes probes over open')
            for result in pool.map(sweep, sorted(districts)):
                print(*result,flush=True)
            print('test row_parts bands')
            for test in sorted(nb):
                print(test,nr[test],nb[test])
            total = sum(map(len, data.values()))
            require(total == 435 and sum(nb.values()) == 617, nr, nb)
            print('verified stage11 rows', total, 'bands', sum(nb.values()), 'open 0')


if __name__ == '__main__':
    main()
