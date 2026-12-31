"""Build tested variants of the mixed verifier. Preserve the baseline sources."""

from pathlib import Path
from shutil import copyfile, copytree

from derive import PREV, ROOT, changed


def focus(s):
    s = changed(
        s,
        (
            "struct Cover {",
            """#ifdef DOUBLE_POINT
#include "collision.hpp"
#endif
#ifdef FORCED_PATH
#include "forced.hpp"
#endif
#ifdef VERTEX_WEIGHT
#include "weights.hpp"
#endif
#ifdef SMALL_CHARTS
#include "charts.hpp"
#endif
struct Cover {
#ifdef VERTEX_WEIGHT
    Weights weights;
#endif
#ifdef FORCED_PATH
    Collision::Trials transfers;
#endif
#ifdef DOUBLE_POINT
    vector<Cut> conflict;
    bool testedConflict=false;
    bool collision(Why &best) {
        if(M.J!=3||M.d!=12||ell!=17||M.forms.size()!=1||h.G>N/2)return false;
        if(!testedConflict){
            testedConflict=true;
            Collision::System u(V,h.t,ell,M.e);
            u.build();
            if(u.certify())conflict.swap(u.bad);
        }
        if(conflict.empty())return false;
        Why v;
        for(auto k:conflict){
            if(h.ctr->eval(k)<=SLACK*W)return false;
            if(h.dom->range(k).first<=0)v.v.push_back(k);
        }
        v.reduce(*h.dom);
        if(best.v.empty()||v.v.size()<best.v.size())best.v.swap(v.v);
        return true;
    }
#endif""",
        ),
        (
            '#include "contacts.hpp"',
            """#include "contacts.hpp"
#include "reuse.hpp"
#ifdef CHECK_FRONTIER
#include "frontier.hpp"
#endif
#ifdef END_WINDING
#include "winding.hpp"
#endif
#ifndef SKIP_RAYS
#include "rays.hpp"
#ifdef AXIS_IMAGES
#include "images.hpp"
#endif
#ifdef SPIN
#include "spin.hpp"
#endif
#endif""",
        ),
        (
            "        h.t = t;",
            """#ifdef VERTEX_WEIGHT
        weights.init(M,V,t,G);
#endif
#ifdef FORCED_PATH
        transfers.reset();
#endif
#ifdef DOUBLE_POINT
        conflict.clear();
        testedConflict=false;
#endif
#ifdef SPIN
        resetSpin();
#endif
#ifndef SKIP_RAYS
        preparedLines=false;
#ifdef AXIS_IMAGES
        imagesReady=false;
#endif
#endif
        h.t = t;""",
        ),
        (
            "    bool branch(Poly &p, int depth) {",
            """    bool branch(Poly &p, int depth) {
#ifndef SKIP_INHERIT
        Span span(learned);
        if(!propagate(p))return false;
#endif""",
        ),
        (
            "            e.reduce(p);",
            """            e.reduce(p);
#ifndef SKIP_INHERIT
            if(e.v.size()>=2 && e.v.size()<=9 && learned.size()<64 && learned.size()<span.old+5)
                learned.push_back(e);
#endif""",
        ),
        (
            """        if (!h.radial)
            for (int k : seeds)
                if (!done && k != last)
                    done = probe(k);""",
            """        if(done<0)return false;
#ifdef SPIN
        if(!done && !h.radial && spinGap(best)){
            if(best.v.empty())return false;
            if(best.v.size()==1)done=1;
        }
#endif
#ifndef SKIP_RAYS
#ifdef AXIS_IMAGES
        if(!done && !h.radial && imageGap(best)){
            if(best.v.empty())return false;
            if(best.v.size()==1)done=1;
        }
#endif
        if(!done && !h.radial && lineGap(best)){
            if(best.v.empty())return false;
            if(best.v.size()==1)done=1;
        }
#endif
#ifndef SKIP_HISTORY
        if (!h.radial && !done)
            for(int k:hitSamples)if(k!=last && !done)done=probe(k);
        if (!h.radial && !done && (best.v.empty() || best.v.size()>3 || depth<2))
            for (int k : seeds)
                if (!done && k != last && find(hitSamples.begin(),hitSamples.end(),k)==hitSamples.end())
                    done = probe(k);
#else
        if (!h.radial)
            for (int k : seeds)
                if (!done && k != last)
                    done = probe(k);
#endif""",
        ),
        (
            """        if (reason >= 0)
            last = reason;""",
            """        if (reason >= 0){
#ifndef SKIP_HISTORY
            promote(reason);
#endif
            last = reason;
        }""",
        ),
    )
    return changed(
        s,
        (
            "        if (!DIRECT && short_a && b.l >= F - F / 16 && b.r <= F + F / 16) {",
            """        if (!DIRECT && ((short_a && b.l >= F - F / 16 && b.r <= F + F / 16)
#ifdef CHECK_FRONTIER
            || rejectSmallTranslation()
#endif
        )) {""",
        ),
        (
            "        int done = 0;",
            """        int done = 0;
#ifdef QUARTER
        if(!h.radial && Weights::quarter(M,V,h.t,h.G,p,center,best)){
            if(best.v.empty())return false;
            done=1;
        }
#endif
#ifdef VERTEX_WEIGHT
        if(!done && weights.exclude(p,center,h.radial,best)){
            if(best.v.empty())return false;
            done=1;
        }
#endif
#ifdef FORCED_PATH
        if(!done && !h.radial && transfers.test(M,V,h.t,h.G,p,center,best)){
            if(best.v.empty())return false;
            done=1;
        }
#endif
#ifdef DOUBLE_POINT
        if(!done && !h.radial && collision(best)){
            if(best.v.empty())return false;
            done=1;
        }
#endif
#ifdef CHECK_FRONTIER
        if(!done && liftFailure(center,p,best)) {
            if(best.v.empty()) return false;
            done=1;
        }
#endif""",
        ),
        (
            "        if (last >= 0)",
            """#ifdef DOUBLE_POINT
        if (!done && last >= 0)
#else
        if (last >= 0)
#endif""",
        ),
        (
            "            bool ok = setup(q, c) && branch(q, 0);",
            """            bool ok =
#ifdef CHECK_FRONTIER
                liftedPaths(c) &&
#endif
                setup(q, c) && branch(q, 0);""",
        ),
        (
            "        if (!setup(p, c))",
            """#ifdef CHECK_FRONTIER
        if(!liftedPaths(c))return false;
#endif
#ifdef END_WINDING
        if(endpointWinding() && !p.clip({0,-U,0,-U/384}))return false;
#ifdef OUTER_WINDING
        if(!outerWinding(p))return false;
#endif
#endif
#ifdef SMALL_CHARTS
        if(smallCovered(M,V,t,G) && !p.clip({0,-U,0,-U/1024}))return false;
#endif
        if (!setup(p, c))""",
        ),
    )


def advanced(s):
    # Closely follow the optional 23-gon filters. The 29-gon requires
    # d >= 5 for radial projection. The unpaired 19-gon sign case is disabled.
    s = changed(
        s,
        (
            "            if (deg[i] < best) {",
            """#ifdef P29_FORBID
            for(int u : rows[i])
                if(!off[u] && !allowed(u) && !forbid(u))return false;
#endif
            if (deg[i] < best) {""",
        ),
        (
            """            done = probe(-j);""",
            """#ifdef END_CONTACTS
            if(j<=int(M.A.size())+1 || j==int(M.A.size()+M.B.size()))
#endif
            done = probe(-j);""",
        ),
        (
            "        h.axis = h.loc(1, 1);",
            """        h.axis = h.loc(1, 1);
#ifdef FLEXIBLE
        I score=N*10;
        for(int k=0;k<h.cn/2;++k) {
            auto [i,j]=h.xy[k];
            if(Local::norm(i,j)>4)continue;
            Arc q=h.g.range[k]+t+t;
            I s0=abs(mod(q.mid()+N/2,N)-N/2)+2*q.width();
            if(s0<score){score=s0;h.axis=k;}
        }
#endif""",
        ),
        (
            "    bool possible(int u) {",
            """    bool possible(int u) {
#ifdef UNPROJECT
        if(!radial && vertex && G<=N/2 && d>=5 && !radialColumn(u))return false;
#endif""",
        ),
        (
            "#elif defined(P19_REDUCE)",
            """#elif defined(P19_REDUCE)
#error P19_REDUCE requires P19_AXIS""",
        ),
    )
    pos = s.index("    bool radialColumn(int u) {")
    end = s.index("    bool possible(int u) {")
    radial = (
        s[pos:end]
        .replace("return block(", "return radialBlock(")
        .replace("if (!block(", "if (!radialBlock(")
    )
    return (
        s[:pos]
        + """    bool radialBlock(Test z) {
#ifdef UNPROJECT
        if(!radial) {
            auto a=z.p;
            ck(a.y==0 && z.h==0);
            Cut k{a.x-a.v,-a.v,a.z,0};
            if(max({abs(k.x),abs(k.y),abs(k.z)})>4*U)return true;
            return block({k,{},0});
        }
#endif
        return block(z);
    }
"""
        + radial
        + s[end:]
    )


def build(src, out):
    dst = out / "p29"
    copytree(src, dst)
    copytree(src.parent / "seventeen", out / "seventeen")
    for name in (
        "rays.hpp",
        "reuse.hpp",
        "pairs.hpp",
        "frontier.hpp",
        "spin.hpp",
        "images.hpp",
        "winding.hpp",
        "collision.hpp",
        "weights.hpp",
    ):
        copyfile(ROOT / name, dst / name)
    for number, name in (("", "外沿闭路"), ("1", "外沿奇标")):
        paths = ROOT.parents[1] / f"复核记录/二十九边形/{name}.txt"
        if not paths.is_file():
            continue
        rows = paths.read_text().splitlines()
        if len(rows) != 182:
            raise ValueError("incomplete frontier data")
        with (dst / f"frontier{number}.inc").open("w") as out_file:
            for row in rows:
                a, b, *counts = map(int, row.split())
                if len(counts) != 29 or not all(1 <= x <= 29 for x in counts):
                    raise ValueError("invalid frontier data")
                print(
                    "{%d,%d,{%s}}," % (a, b, ",".join(map(str, counts))), file=out_file
                )
    trials = ROOT.parents[1] / "复核记录/二十九边形/内点传递.txt"
    if trials.is_file():
        copyfile(ROOT / "forced.hpp", dst / "forced.hpp")
        with (dst / "forced.inc").open("w") as f:
            for line in trials.read_text().splitlines():
                raw = list(map(int, line.split()))
                if not 23 <= len(raw) <= 63:
                    raise ValueError("invalid trial")
                print("{" + ",".join(map(str, raw)) + "},", file=f)
    p = dst / "orbit.hpp"
    p.write_text(advanced(focus(p.read_text())))
    (dst / "sides.hpp").write_text(
        changed((PREV / "sides.hpp").read_text(), ("const Chain &f", "const Family &f"))
    )
    p = dst / "sweep.cpp"
    p.write_text(
        changed(
            p.read_text(),
            (
                '#include "corner.hpp"',
                '#include "corner.hpp"\n#include "sides.hpp"\n'
                '#ifdef JOINT_NORMALS\n#include "pairs.hpp"\n#endif',
            ),
            (
                "            if (!M.normals(V, t))",
                """#ifdef JOINT_NORMALS
            if(M.forms.size()==1&&!sameSet(M.forms[0],V,t))return;
#elif defined(SIDES)
            if(M.forms.size()==1&&!contactSides(M.forms[0],V,t))return;
#endif
            if (!M.normals(V, t))""",
            ),
            (
                "        G = min(G, upperG(V));",
                """#ifdef CHECK_FRONTIER
        if(Cover::stepGap(V,M.J) || (M.J && !M.e && Cover::stepGap(V,0)))return;
#endif
        G = min(G, upperG(V));""",
            ),
        )
    )
    copyfile(ROOT / "filter.cpp", dst / "filter.cpp")
    (dst / "endpoints.hpp").write_text(
        changed(
            (PREV / "endpoints.hpp").read_text(),
            ("6 <= d && d <= 10 && m.J <= 11", "8 <= d && d <= 13 && m.J <= 14"),
            ("G / 2, 5 * F", "G / 2, 6 * F"),
        )
    )
    return dst


if __name__ == "__main__":
    import argparse

    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("src", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    build(a.src, a.out)
