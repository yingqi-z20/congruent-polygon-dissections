#include "small.hpp"
#include <fstream>
int main(int argc,char**argv){
    check(argc==3);
    ifstream base(argv[1]),extra(argv[2]);
    check(bool(base)&&bool(extra));
    int groups=0,count[5][2]{},depth[6]{};
    exceptions(base,[&](int id,int type,const Logic& g,const Box& b,Seed,Fixed a){
        int t,k,n,j,e;
        check(bool(extra>>t>>k>>n>>j>>e));
        check(t==id&&k==type&&n==a.n&&j==a.b&&e==a.e);
        ++groups;
        auto visit=[&](const Box& r,Seed s){
            check(r.l==b.l&&r.r==b.r);
            check(a.excludes(r,s,g));
            count[type][b.chart]++;depth[s.levels]++;
        };
        cover(extra,b,0,visit);
    });
    string more;
    check(!(extra>>more)&&extra.eof());
    int sides=0,angles=0;
    for(int n=31;n<N0;n++)if(gcd(n,30)==1){
        sides++;
        for(int j=1;j<n;j++)angles+=gcd(n,j)==1;
    }
    for(int k:{2,4})cout<<"type "<<k<<" large-center "<<count[k][0]<<" small-center "<<count[k][1]<<"\n";
    for(int i=1;i<=5;i++)cout<<"depth "<<i<<" leaves "<<depth[i]<<"\n";
    cout<<"verified 31 <= n < "<<N0<<" with gcd(n,30)=1; sides "<<sides
        <<" primitive rotations "<<angles<<" supplementary trees "<<groups<<"\n";
}
