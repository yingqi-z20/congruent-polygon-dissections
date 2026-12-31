"""Keep track of t + k a at the half-turn-difference resonance."""

from shutil import copytree
from derive import changed


def build(source, out):
    dst = out / "p23"
    copytree(source, dst)
    copytree(source.parent / "seventeen", out / "seventeen")
    angles = dst / "angles.hpp"
    code = angles.read_text()
    code = changed(
        code,
        (
            "struct Arc {",
            """struct Region;
struct Arc {
    // In a signed branch, u a + v b + w t + z. A generic arc has
    // no such information and is handled as in the original calculation.
    inline static const Region *region = nullptr;
    inline static int step = 0;
    inline static I bottom = 0, top = 0;""",
        ),
        (
            "    I l = 0, r = 0;",
            """    I l = 0, r = 0;
    int u = 0, v = 0, w = 0;
    I z = 0;
    bool tracked = false;
    void refine();""",
        ),
        (
            "Arc operator-() const { return {-r, -l}; }",
            "Arc operator-() const { return {-r,-l,-u,-v,-w,-z,tracked}; }",
        ),
        (
            "Arc operator+(I z) const { return {l + z, r + z}; }",
            "Arc operator+(I d) const { return {l+d,r+d,u,v,w,z+d,tracked}; }",
        ),
        (
            "Arc operator+(Arc a) const { return {l + a.l, r + a.r}; }",
            """Arc operator+(Arc a) const {
        if (!tracked || !a.tracked) return {l+a.l,r+a.r};
        Arc result{l+a.l,r+a.r,u+a.u,v+a.v,w+a.w,z+a.z,true};
        if (region && result.w) result.refine();
        return result;
    }""",
        ),
        ("        return {lo, hi};", "        return {lo,hi,a,b,0,0,true};"),
    )
    angles.write_text(
        code
        + """
inline void Arc::refine(){
    // t + step*a is between bottom and top, in grid units.
    auto t = region->bounds(u-w*step,v);
    I a = max(l, t.l+z+min(w*bottom,w*top));
    I b = min(r, t.r+z+max(w*bottom,w*top));
    if (a<=b) { l=a; r=b; }
}
"""
    )
    gp = dst / "gap.hpp"
    gp.write_text(
        changed(
            gp.read_text(), ("auto [l, r] = range[i];", "I l=range[i].l,r=range[i].r;")
        )
    )
    p = dst / "orbit.hpp"
    p.write_text(
        changed(
            p.read_text(),
            (
                "    bool run(Arc t, I G, int res, Center c) {",
                """    bool run(Arc t, I G, int res, Center c) {
        ck(Arc::region==nullptr);
        if(!V.zero({-2,2,-23}) || t.width()>F/12)
            return regular(t,G,res,c);
        auto a=V.bounds(1,0);
        if(a.width()>F/12) return regular(t,G,res,c);
        int k = a.mid()>3*D2 ? 2 : (M.forms.front().ell<=23 ? 3 : 4);
        Arc span=V.bounds(k,0)+t;
        I mid=divfloor(span.mid()+D2/2,D2)*D2;
        if (mid<=span.l||mid>=span.r) return regular(t,G,res,c);
        t={t.l,t.r,0,0,1,0,true};
        Arc::region=&V; Arc::step=k;
        for(int d:{-1,1}){
            Arc::bottom=d<0?span.l:mid; Arc::top=d>0?span.r:mid;
            if(regular(t,G,res,c)){
                Arc::region=nullptr;
                return true;
            }
        }
        Arc::region=nullptr;
        return false;
    }
    bool regular(Arc t, I G, int res, Center c) {""",
            ),
        )
    )
    return dst
