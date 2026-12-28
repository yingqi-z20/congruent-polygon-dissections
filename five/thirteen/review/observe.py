"""Instrument temporary sources. The proof sources stay unchanged.

For the logic and three-dimensional bounds we reuse the independent n=11
observers. They only take row indices, prohibitions, and integer half-spaces.
For angle cells use their orientation-preserving chart for BOTH parities,
since the parameterization of this proof is the same on the two charts.
"""
from pathlib import Path
import re
from shutil import copyfile


HERE = Path(__file__).resolve().parent
SRC = HERE.parent
FIVE = SRC.parent
COMMON = FIVE/'review'


def check(test, *detail):
    if not test:
        raise ValueError(*detail)


def edit(path, *pairs):
    t = path.read_text()
    for old, new in pairs:
        check(t.count(old) == 1, path, old)
        t = t.replace(old, new)
    path.write_text(t)


def angles(dest):
    # Only the positive-residue chart is used. Drop the obsolete second
    # chart's special conditions, and replace 11 throughout the period tests.
    t = (COMMON/'angles_audit.hpp').read_text()
    t = t[:t.index('template<class Points> void negative_fold')] + '}\n'
    a, b = t.index('    if(!positive)'), t.index('    if(global)')
    t = t[:a] + '    need(positive);\n' + t[b:]
    t = t.replace(',bool half=false', '')
    t = re.sub(r'\b11\b', '13', t)
    (dest/'angles_audit.hpp').write_text(t)
    edit(dest/'angles.hpp',
         ('#include <set>', '#include <set>\n#include "angles_audit.hpp"'),
         ('if (A[i].valid())\n                fn(A[i], i - 1);', '''AngleAudit::clipped(v, r, i-1, A[i].v);
            auto z = AngleAudit::hull(A[i].v);
            ck(z.size() == A[i].v.size());
            if (A[i].valid())
                fn(A[i], i - 1);
            else AngleAudit::excluded(A[i].v, true);'''),
         ('ck(lo <= hi);', '''ck(lo <= hi);
        bool left=false, right=false;
        for(auto p:v){
            AngleAudit::bounds(p.x,p.y,p.h,a,b,F,lo,hi);
            Z w=(Z(p.x)*a+Z(p.y)*b)*F;
            left|=w<Z(lo+1)*p.h;
            right|=w>Z(hi-1)*p.h;
        }
        ck(left && right);'''))
    edit(dest/'gap.hpp',
         ('auto f = V.fold(R);', 'auto f = V.fold(R);\n        AngleAudit::positive_fold(V.v, f);'),
         ('bool permit(int i, I f, I b, Ray &cut) const {', '''bool permit(int i, I f, I b, Ray &cut) const {
        bool ok=old_permit(i,f,b,cut);
        if(!ok){
            auto [l,r]=range[i];
            ck(0<=f && 0<=b && f+b<N && l<=r && r-l<N);
            // For a point test the closed allowed sets directly. Otherwise
            // an admissible angle in the interior would lie in (l,r).
            for(I u=l/N-2;u<=l/N+2;u++) {
                I k=u*N;
                if(l==r)ck(l!=k && (l<k+f || l>k+N-b));
                else ck(!(l<k&&k<r) && (r<=k+f || l>=k+N-b));
            }
        }
        return ok;
    }
    bool old_permit(int i, I f, I b, Ray &cut) const {'''))


def poly(dest):
    copyfile(COMMON/'farkas.hpp', dest/'farkas.hpp')
    edit(dest/'poly.hpp',
         ('struct Poly {', '#include "farkas.hpp"\nstruct Poly {'),
         ('if (yes.empty())\n            return false;', '''if (yes.empty()) {
            Farkas::empty(planes, V, p);
            return false;
        }'''),
         ('''for (auto &v : V) {
            I w = v.approx(p);
            l = min(l, w);
            r = max(r, w);
        }
        return {l - eps, r + eps};''',
          '''size_t left=0,right=0;
        for(size_t k=0;k<V.size();++k){
            I w=V[k].approx(p);
            if(w<l)left=k;
            if(w>r)right=k;
            l=min(l,w);
            r=max(r,w);
        }
        Farkas::bounds(planes,V,p,l-eps,r+eps,left,right);
        return {l - eps, r + eps};'''))


def paired(dest, mixed):
    for name in ('paired.hpp', 'local_graph.hpp'):
        copyfile(COMMON/name, mixed/name)
    edit(mixed/'logic.hpp',
         ('struct Logic:Local {', '#include "paired.hpp"\nstruct Logic:Local {\n    int radius;'),
         ('Local(r,f),off(cn)', 'Local(r,f),radius(r),off(cn)'),
         ('template<class F> bool run(F allowed,int root=-1){', '''template<class Func> bool run(Func allowed,int root=-1){
        ck(root==-1 || root==0);
        vector<int> banned(cn);
        bool ok=old_run([&](int j){
            if(allowed(j))return true;
            banned[j]=1;
            return false;
        },root);
        if(!ok)++Paired::stats.force;
        return Paired::observed(*this,radius,root==0,ok,banned);
    }
    template<class Func> bool old_run(Func allowed,int root){'''))
    edit(dest/'orbit.hpp',
         ('bool tryPoint(Sample s, bool isvertex = false, bool complete = false, int index = 0) {',
          '''bool tryPoint(Sample s, bool isvertex = false, bool complete = false, int index = 0) {
        bool ok=old_tryPoint(s,isvertex,complete,index);
        if(ok){
            ++Paired::stats.queries;
            return true;
        }
        ++Paired::stats.extra;
        vector<int> banned(cn);
        for(int j=0;j<cn;j++)banned[j]=(seen[j]==serial && !memo[j]);
        return Paired::observed(*this,radius,s.X,false,banned);
    }
    bool old_tryPoint(Sample s, bool isvertex, bool complete, int index) {'''))


def prepare(work):
    dest, mixed = work/'thirteen', work/'mixed'
    for sub in [dest, mixed]:
        sub.mkdir()
    for name in ['logic.hpp', 'local.hpp']:
        copyfile(FIVE/'mixed'/name, mixed/name)
    for p in [*SRC.glob('*.hpp'), SRC/'sweep.cpp']:
        copyfile(p, dest/p.name)
    angles(dest)
    poly(dest)
    paired(dest, mixed)
    return dest/'sweep.cpp'

