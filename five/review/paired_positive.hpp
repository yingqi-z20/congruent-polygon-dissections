// Compile after the definition of Atom. Recover the condition tested by
// Joint::possible directly from the geometry of two reflected columns.
namespace Paired {
static void refute_joint(const vector<Atom*>& xs){
    ++stats.joint;
    check(!xs.empty()&&xs.size()<=5);
    int n=int(xs.size()),cn=xs[0]->cn;
    Task t;
    t.incompatible.assign(n,vector<unsigned>(cn));
    t.selected.assign(cn,0);
    for(int j=0;j<n;++j){
        const Atom& a=*xs[j];
        check(a.X&&a.cn==cn);
        t.add(get(a,a.audit_radius),a.audit_ban);
        for(int k=0;k<j;++k){
            const Atom& b=*xs[k];
            check(a.j!=b.j&&a.g==b.g&&a.t.l==b.t.l&&a.t.r==b.t.r);
            for(int u=1;u<cn;u+=2){
                Arc s=a.g->range[u/2];
                I x=(a.j+b.j)*(F/2);
                I lo=2*a.t.l+s.l+x,hi=2*a.t.r+s.r+x;
                I multiple=(lo>=0?(lo+N/2)/N:(lo-N/2)/N)*N;
                if(multiple-F<=lo&&hi<=multiple+F){
                    t.incompatible[j][u]|=1u<<k;
                    t.incompatible[k][u]|=1u<<j;
                }
            }
        }
    }
    t.refute(true);
}
} // namespace Paired
