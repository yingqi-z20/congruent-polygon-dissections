"""Build the 23-gon mixed verifier from the checked 19-gon source.

Usage: python3 -B five/twentythree/derive.py PATH
       python3 -B PATH/p23/replay.py --out OUT [--jobs N --last K ...]

Only the mixed sweep, its word/walk restrictions and its cheap proposal
strategy are used. No 19-gon-specific label weights are imported.
"""
from pathlib import Path
import argparse
import re

ROOT = Path(__file__).resolve().parent
BASE = ROOT.parent/'nineteen'


def changed(s, *pairs):
    for src, dst in pairs:
        if src not in s:
            raise ValueError('missing text', src)
        s = s.replace(src, dst)
    return s


def adapt(name):
    s = (BASE/name).read_text()
    s = re.sub(r'\b19\b', '23', s)
    if name == 'angles.hpp':
        s = changed(s, ('以十九分之一', '以二十三分之一'))
    elif name == 'walk.hpp':
        s = changed(s, ('J<=15', 'J<=19'), ('(18-J)', '(22-J)'))
    elif name == 'test.hpp':
        s = changed(s, ('* 34 + 99', '* 28 + 99'))
    elif name == 'shape.hpp':
        s = changed(s, ('38', '46'), ('18 + e', '22 + e'),
                    ('J <= 15', 'J <= 19'), ('d <= 8', 'd <= 10'),
                    ('B >= 10', 'B >= 12'), ('/160', '/240'), ('/ 160', '/ 240'))
    elif name == 'orbit.hpp':
        s = changed(s, ('bans[20]', 'bans[24]'), ('.98635', '.99068'),
                    ('d >= 5', 'd >= 6'), ('M.d >= 3', 'M.d >= 4'),
                    ('b.l >= 10 * F && b.r <= 10 * F', 'b.l >= 12 * F && b.r <= 12 * F'),
                    ('/ 160', '/ 240'), ('-U / 256', '-U / 384'))
    elif name == 'corner.hpp':
        s = changed(s, ('G, 8, 0', 'G, 10, 0'), ('10 * D2', '12 * D2'), ('9 * D2', '11 * D2'),
                    ('10 * F', '12 * F'), ('9 * F', '11 * F'))
    elif name == 'sweep.cpp':
        s = changed(s, ('18 - M.e', '22 - M.e'), ('-17 : -18', '-21 : -22'),
                    ('{10 * F, 9 * F', '{12 * F, 11 * F, 10 * F, 9 * F'),
                    ('M.d==8', 'M.d==10'), ('3 : 15', '3 : 19'), ('d <= 8', 'd <= 10'))
        s += '\nstatic_assert(!DIRECT);\n'
    return s


def vertices(direct):
    """Check every vertex subset by cyclic bit operations, independently of chains()."""
    require(not direct, 'mixed case only')
    sets = defaultdict(set)
    for e in (0, 1):
        far = 22+e
        def pair(k):
            return 1 << (k//2) | 1 << (((46-k) % 46)//2)
        nearest, farthest = pair(e), pair(far)
        for m in range(1, 1 << 23):
            if m & nearest or not m & farthest:
                continue
            if m & ((m >> 11) | (m << 12)):
                continue
            # Some member starts a covering open semicircle.
            if not any(m >> i | (m & ((1 << i)-1)) << (23-i) < 1 << 12
                       for i in range(23) if m >> i & 1):
                continue
            y = tuple(k for k in range(e, far+1, 2) if not m & pair(k))
            j = y[-1]
            if j > 19:
                continue
            x = tuple(e+2*i for i in range(23) if m >> i & 1)
            d = (max(x) - min(x))//2
            require(10-j//2 <= d <= 10, 'diameter or chain', x)
            sets[j, d].add((x, y))
    require((len(sets),sum(map(len, sets.values()))) == (110,10816), 'vertex groups')
    return sets


def runner():
    original = (BASE/'replay.py').read_text()
    vertices_src = Path(__file__).read_text().split('\ndef vertices(', 1)[1].split('\ndef runner(', 1)[0]
    s = original[:original.index('def vertices(')] + 'def vertices(' + vertices_src
    s += original[original.index('def check_forms('):]
    s = s[:s.index('FINAL =')] + s[s.index('# resolution'):]
    s = s[:s.index('                if not direct and level == 11')] + s[s.index('                break\n    raise RuntimeError'):]
    s = s[:s.index('    variants =')] + s[s.index("    p.add_argument('--resume'"):]
    s = s[:s.index("    p.add_argument('--direct'")] + s[s.index("    p.add_argument('--last'"):]
    s = s[:s.index('    if a.direct:')] + s[s.index('    if not a.fast:'):]
    s = s[:s.index('        sources =')] + """        src = ROOT/'fast.cpp'
        exe = Path(tmp)/'runner'
        sp.run([a.cxx, *options, src, '-o', exe], check=True)
        cover([exe]*(a.last+1), a.out, a.jobs, False, a.last, a.resume)


if __name__ == '__main__':
    main()
"""
    return changed(s, ('19*F', '23*F'), ('19*z', '23*z'), ('p19-angles', 'p23-angles'),
                   ('direct or mixed vertex groups', 'mixed vertex groups of the regular 23-gon'))


def build(base):
    target = base/'p23'
    target.mkdir(parents=True)
    common = base/'seventeen'
    common.mkdir()
    for name in ('logic.hpp', 'local.hpp'):
        (common/name).write_bytes((ROOT.parent/'seventeen'/name).read_bytes())
    for name in ('angles.hpp', 'poly.hpp', 'gap.hpp', 'test.hpp', 'project.hpp', 'shape.hpp',
                 'corner.hpp', 'orbit.hpp', 'walk.hpp', 'sweep.cpp', 'walk.cpp', 'fast.cpp'):
        (target/name).write_text(adapt(name))
    (target/'replay.py').write_text(runner())


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('base', type=Path)
    build(p.parse_args().base)
