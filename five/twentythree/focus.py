"""Generate a variant with disjunction containment and early column tests.

Does not change the input and output format. The inserted snippets are
small modifications to the generated 23-gon source. The first five
stages use the unchanged baseline.
"""

from pathlib import Path
from shutil import copyfile, copytree
from derive import changed

ROOT = Path(__file__).resolve().parent


def build(src, out):
    dst = out / "p23"
    copytree(src, dst)
    copytree(src.parent / "seventeen", out / "seventeen")
    copyfile(ROOT / "prune.hpp", dst / "prune.hpp")
    p = dst / "orbit.hpp"
    s = p.read_text()
    s = (
        s[: s.index("struct Why {")]
        + '#include "prune.hpp"\n'
        + s[s.index("struct Search : Logic") :]
    )
    s = changed(
        s,
        (
            "            if (deg[i] < best) {",
            """            for(int u : rows[i])
                if(!off[u] && !allowed(u) && !forbid(u))return false;
            if (deg[i] < best) {""",
        ),
        (
            "            if (best.v.empty() || e.v.size() < best.v.size()) {",
            """            e.reduce(p);
            if (best.v.empty() || e.v.size() < best.v.size()) {""",
        ),
    )
    # Optionally keep only the endpoint contacts among the X vertices.
    # All complete Y contacts and the requested seeds remain.
    s = changed(
        s,
        (
            "            done = probe(-j);",
            """            if (j <= int(M.A.size())+1 || j == int(M.A.size()+M.B.size())
#ifndef END_CONTACTS
                || true
#endif
            ) done = probe(-j);""",
        ),
    )
    s = changed(
        s,
        (
            "        h.axis = h.loc(1, 1);",
            """        h.axis = h.loc(1, 1);
#ifdef FLEXIBLE
        // Pick one negative-column angle for all contacts.
        // The score affects only which sign to split on.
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
        if(!radial && vertex && G<=N/2 && d>=4 &&
           !radialColumn(u))return false;
#endif""",
        ),
    )
    pos = s.index("    bool radialColumn(int u) {")
    end = s.index("    bool possible(int u) {")
    f = (
        s[pos:end]
        .replace("return block(", "return radialBlock(")
        .replace("if (!block(", "if (!radialBlock(")
    )
    s = (
        s[:pos]
        + """    bool radialBlock(Test z) {
#ifdef UNPROJECT
        if(!radial) {
            // alpha=c/(c+x), unused coordinate, eta=y/(c+x).
            // All these radial inequalities have zero angular error left.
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
        + f
        + s[end:]
    )
    p.write_text(s)
    copyfile(ROOT / "sides.hpp", dst / "sides.hpp")
    p = dst / "sweep.cpp"
    s = changed(
        p.read_text(),
        ('#include "corner.hpp"', '#include "corner.hpp"\n#include "sides.hpp"'),
        (
            "            if (!M.normals(V, t))",
            """#ifdef SIDES
            if(M.forms.size()==1&&!contactSides(M.forms[0],V,t))return;
#endif
            if (!M.normals(V, t))""",
        ),
    )
    p.write_text(s)
    return dst
