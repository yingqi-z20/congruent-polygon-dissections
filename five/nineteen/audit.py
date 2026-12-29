"""Verify archive continuity and compare a fresh mixed replay if supplied.

Runs no geometry search. Rebuilds the vertex sets directly from bit masks.
"""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import subprocess as sp
import sys
from replay import ROOT, PLAN, FINAL, check_row, require, vertices

LOG = ROOT.parents[1]/'复核记录'/'十九边形'
MIXED = ['mixed']*2 + ['word'] + ['walk']*2 + ['tag']*3 + ['fine']*2 + ['reduced','drift']


def bands():
    for part in ('h3','offset'):
        lines = (LOG/(part+'.txt')).read_text().splitlines()
        order = [(i,16) for i in range(16)] if part == 'h3' else [
            (b,j,n) for b,n in enumerate((128,256)) for j in range(n)]
        require(len(lines) == 2*len(order), part)
        boxes = certificates = 0
        for i,t in enumerate(order):
            if part == 'h3':
                head = rf'n=19 v={t[0]}/16 boxes (\d+)\s+certificates (\d+)'
                tail = ''
            else:
                head = rf'n=19 beta={t[0]} a={t[1]}/{t[2]} leaves=(\d+) made=(\d+) unresolved=0'
                tail = r'dual \d+'
            m = re.fullmatch(head+r'\s+cpu [0-9.]+', lines[2*i])
            details = lines[2*i+1]
            require(m and re.fullmatch(tail+r'(?:\s+\d+:\d+/\d+)+\s*', details), t)
            a,b = map(int, m.groups())
            shown = sum(map(int,re.findall(r':(\d+)/', details)))
            # cover.cpp records certificates of type 1 without a visits[1]
            # count only when beta=0. The printed detail skips that class.
            require(a > 0 and b >= shown and
                    (b == shown or (part == 'offset' and t[0] == 0)), t)
            boxes += a
            certificates += b
        print(part, len(order), boxes, certificates)
    ap = LOG/'ap.txt'
    summary = sp.check_output([sys.executable,'-B',ROOT.parents[1]/'oddsmall'/'prime_ap_log.py',
                               ap,'19'])
    require(summary == (LOG/'ap_summary.txt').read_bytes(), 'ap')
    rows = (LOG/'ap_gcc.txt').read_text().splitlines()
    require(len(set(rows)) == 4 and set(rows) <= set(ap.read_text().splitlines()), 'ap_gcc')
    print('ap', summary.decode().splitlines()[-1])


def verify(names, direct, fresh):
    form = (LOG/names[0]/'forms.txt').read_bytes()
    sets = vertices(direct)
    counts = {k:len(v) for k,v in sets.items()}
    counter = Counter()
    for line in form.decode().splitlines():
        a,b = line.split(' Y ')
        j,d,k,ell,*xs = map(int,a.split())
        require(k == counter[j,d] and 2*ell == max(xs)+min(xs) and len(sets[j,d]), line)
        sets[j,d].remove((tuple(xs),tuple(map(int,b.split()))))
        counter[j,d] += 1
    require(counter == counts and not any(sets.values()), 'vertex sets')
    if fresh:
        require((fresh/'forms.txt').read_bytes() == form, 'fresh forms')
    prev = None
    for lv,name in enumerate(names):
        folder = LOG/name
        def get(f):
            raw = (folder/f).read_bytes()
            if direct:
                require(raw == (LOG/'direct_gcc'/f).read_bytes(), 'direct_gcc', f)
            if fresh and (fresh/f'stage{lv}.txt').exists():
                require(raw == (fresh/f).read_bytes(), 'fresh', f)
            return raw
        def report(path):
            lines = (path/'summary.txt').read_text().splitlines()
            row, = (r for r in lines if r.startswith(f'{lv} '))
            return row
        require(get('forms.txt') == form, lv)
        if lv and name != names[lv-1]:
            require((folder/'input.txt').read_text().strip() == prev, 'input digest', lv)
        prev = report(folder)
        if direct:
            require(prev == report(LOG/'direct_gcc'), lv)
        if fresh and (fresh/f'stage{lv}.txt').exists():
            require(prev == report(fresh), 'fresh summary', lv)
        _,scale,n,*rest = prev.split()
        require(scale == str(PLAN[lv][0]), lv)
        raw = get(f'stage{lv}.txt')
        require(sha256(raw).hexdigest() == rest[-1], lv)
        if lv == 0:
            expected = {(j,d,-1):0 for j,d in counts}
        elif lv == 2:
            expected = {(j,d,idx):m for (j,d,k),m in opened.items()
                        for idx in range(counts[j,d])}
        else:
            expected = dict(opened)
        batch = PLAN[lv][-1]
        require(sum(max(1,(a+batch-1)//batch) for a in expected.values()) == int(n), lv)
        opened, nband = Counter(), Counter()
        for rec in raw.decode().splitlines():
            j,d,i,r = rec.split(' ',3)
            key = int(j),int(d),int(i)
            require(key in expected, key)
            opened[key] += 1
            nband[key] += check_row(r)
        stats = [0]*8
        for line in get(f'group{lv}.txt').decode().splitlines()[1:]:
            j,d,i,*values = map(int,line.split())
            key = j,d,i
            require(len(values) == 8 and min(values)>=0 and values[0] == expected.pop(key)
                    and values[-2:] == [opened[key],nband[key]], key)
            stats = [x+y for x,y in zip(stats, values)]
        require(not expected and stats == list(map(int,rest[:-1])), lv)
        print(name, lv, 'input', stats[0], 'rows', stats[-2], 'bands', stats[-1], rest[-1])
    if direct:
        require(not opened, 'direct unresolved')
    else:
        require(rest[-1] == FINAL and stats[-2:] == [435,617], 'mixed input')
        end = (LOG/'末轮.txt').read_bytes()
        require(end == (LOG/'末轮_gcc.txt').read_bytes(), 'finish mismatch')
        require(end.startswith(f'stage11 {FINAL}\n'.encode()) and
                end.endswith(b'verified stage11 rows 435 bands 617 open 0\n'), 'finish')
        for f in ('归一化','平移链','局部权重'):
            require((LOG/(f+'.txt')).read_bytes() in end, f)
        if fresh:
            found = [i for i in range(len(names)) if (fresh/f'stage{i}.txt').exists()]
            require(found and found == list(range(max(found)+1)), 'fresh prefix')
            print('identical fresh stages 0 through', max(found))


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--mixed',type=Path,help='also compare fresh mixed stages beginning at stage 0')
    args = p.parse_args()
    bands()
    verify(['direct']*7, True, None)
    verify(MIXED, False, args.mixed)
    print('archive accounting OK')
