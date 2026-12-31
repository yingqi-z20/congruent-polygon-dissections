"""Prepare the 29-gon mixed non-AP angular and vertex sweep in a new directory."""

import argparse
import importlib.util
import re
from pathlib import Path
from shutil import copyfile

ROOT = Path(__file__).resolve().parent
BASE = ROOT.parent / "nineteen"
PREV = ROOT.parent / "twentythree"

spec = importlib.util.spec_from_file_location("p23_gen", PREV / "derive.py")
p23 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(p23)
changed = p23.changed


def adapt(name):
    s = re.sub(r"\b19\b", "29", (BASE / name).read_text())
    if name == "angles.hpp":
        return changed(s, ("以十九分之一", "以二十九分之一"))
    if name == "walk.hpp":
        return changed(s, ("J<=15", "J<=24"), ("(18-J)", "(28-J)"))
    if name == "test.hpp":
        return changed(s, ("* 34 + 99", "* 22 + 99"))
    if name == "shape.hpp":
        s = (
            s[: s.index("inline vector<Chain> chains")]
            + '#include "chains.hpp"\n'
            + s[s.index("struct Model {") :]
        )
        return changed(
            s,
            ("38", "58"),
            ("J <= 15", "J <= 24"),
            ("d <= 8", "d <= 13"),
            ("B >= 10", "B >= 15"),
            ("/160", "/384"),
            ("/ 160", "/ 384"),
            ("vector<Chain> forms", "vector<Family> forms"),
            ("Chain p =", "Family p ="),
        )
    if name == "corner.hpp":
        return changed(
            s,
            ("G, 8, 0", "G, 13, 0"),
            ("10 * D2", "15 * D2"),
            ("9 * D2", "14 * D2"),
            ("10 * F", "15 * F"),
            ("9 * F", "14 * F"),
        )
    if name == "orbit.hpp":
        s = (
            s[: s.index("struct Why {")]
            + '#include "prune.hpp"\n'
            + s[s.index("struct Search : Logic") :]
        )
        return changed(
            s,
            ("bans[20]", "bans[30]"),
            (".98635", ".99413"),
            ("d >= 5", "d >= 8"),
            ("M.d >= 3", "M.d >= 5"),
            ("M.d + abs(g) >= 8", "M.d + abs(g) >= 10"),
            ("b.l >= 10 * F && b.r <= 10 * F", "b.l >= 15 * F && b.r <= 15 * F"),
            ("/ 160", "/ 384"),
            ("-U / 256", "-U / 640"),
            (
                "for (int j : M.A)\n            h.bans[j]",
                "for (int j=M.e;j<=M.J;j+=2)\n            h.bans[j]",
            ),
            (
                "    bool proof(int key, Why &e)",
                '#include "contacts.hpp"\n    bool proof(int key, Why &e)',
            ),
            (
                "            int g = M.B[i - M.A.size()];",
                """            if(i>=int(M.A.size()+M.B.size()))
                return optionalContact(i-int(M.A.size()+M.B.size()));
            int g = M.B[i - M.A.size()];""",
            ),
            (
                "        for (int j = 1; !done && j <= int(M.A.size() + M.B.size()); j++)",
                """        int count=int(M.A.size()+M.B.size());
        if(M.forms.size()==1)count+=int(M.forms.front().options.size());
        for (int j = 1; !done && j <= count; j++)""",
            ),
            (
                "            if (best.v.empty() || e.v.size() < best.v.size()) {",
                "            e.reduce(p);\n            if (best.v.empty() || e.v.size() < best.v.size()) {",
            ),
        )
    if name == "sweep.cpp":
        s = changed(
            s,
            ("18 - M.e", "28 - M.e"),
            ("-17 : -18", "-27 : -28"),
            (
                "{10 * F, 9 * F",
                "{15 * F, 14 * F, 13 * F, 12 * F, 11 * F, 10 * F, 9 * F",
            ),
            ("M.d==8", "M.d==13"),
            ("3 : 15", "3 : 24"),
            ("d <= 8", "d <= 13"),
            ("D.r * 3 < 2 * F", "D.r <= (1+M.e)*F"),
            ("{{3, 3, -2}", "{{1, 1, -1-M.e}"),
            (
                "                    cout << endl;",
                """                    cout << " C";
                    for(auto& q : p.options){
                        cout<<" "<<q.j<<" "<<int(q.y)<<" "<<q.x.size();
                        for(int g:q.x)cout<<" "<<p.ell+g;
                    }
                    cout << endl;""",
            ),
        )
        return s + "\nstatic_assert(!DIRECT);\n"
    return s


def runner():
    s = p23.runner()
    s = (
        s[: s.index("def vertices(")]
        + "from groups import vertices\n\n"
        + s[s.index("def check_forms(") :]
    )
    s = changed(
        s,
        ("23*F", "29*F"),
        ("23*z", "29*z"),
        ("p23-angles", "p29-angles"),
        ("regular 23-gon", "regular 29-gon"),
        (
            "        x, y = row.split(' Y ')",
            "        xy, opts = row.split(' C')\n        x, y = xy.split(' Y ')",
        ),
        (
            "forms[j, d].add((tuple(xs), ys))",
            "forms[j, d].add((tuple(xs), ys,tuple(map(int,opts.split()))))",
        ),
        ("(16, 3, 0, 32, 175, 6, 12)", "(16, 3, 0, 32, 175, 6, 42)"),
        ("(32, 3, 4, 40, 190, 6, 5)", "(32, 3, 4, 40, 190, 6, 14)"),
        (
            "            futures = {pool.submit(work, task): n for n, task in enumerate(queue)}",
            """            # Keep the original order on disk, submit wide bands first.
            order = list(range(len(queue)))
            if level >= 7:
                def width(n):
                    total = 0
                    for row in queue[n][1]:
                        a = list(map(int, row.split(' T ')[1].split()))
                        total += sum(y-x for x,y in zip(a[::2],a[1::2]))
                    return total
                order.sort(key=width,reverse=True)
            logical = queue
            if level >= 10:
                from strips import slices
                queue, parent = [], []
                for n in order:
                    key, rows = logical[n]
                    for row in rows:
                        for part in slices(row):
                            check_row(part)
                            queue.append((key,[part]))
                            parent.append(n)
                print('subtasks',level,len(queue),flush=True)
                order = list(range(len(queue)))
            futures = {pool.submit(work, queue[n]): n for n in order}""",
        ),
        (
            "            data = defaultdict(list)\n            stats = [0]*5",
            """            if level >= 10:
                collected = [(key,[0]*5,[],0) for key,_ in logical]
                for n,(key,metrics,rows,nb) in zip(parent, results, strict=True):
                    k,counts0,stored,n0 = collected[n]
                    require(k == key, 'strip key')
                    stored.extend(rows)
                    collected[n] = (k,[a+b for a,b in zip(counts0,metrics,strict=True)],stored,n0+nb)
                results,queue = collected,logical
            data = defaultdict(list)
            stats = [0]*5""",
        ),
        ("m % 500 == 0", "m % (25 if level >= 6 else 500) == 0"),
    )
    return s


def build(base):
    target = base / "p29"
    target.mkdir(parents=True)
    common = base / "seventeen"
    common.mkdir()
    for n in ("logic.hpp", "local.hpp"):
        copyfile(ROOT.parent / "seventeen" / n, common / n)
    for n in (
        "angles.hpp",
        "poly.hpp",
        "gap.hpp",
        "test.hpp",
        "project.hpp",
        "shape.hpp",
        "corner.hpp",
        "orbit.hpp",
        "walk.hpp",
        "sweep.cpp",
        "walk.cpp",
        "fast.cpp",
    ):
        (target / n).write_text(adapt(n))
    for n in ("groups.py", "chains.hpp", "contacts.hpp", "strips.py"):
        copyfile(ROOT / n, target / n)
    copyfile(PREV / "prune.hpp", target / "prune.hpp")
    (target / "replay.py").write_text(runner())


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("base", type=Path)
    build(ap.parse_args().base)
