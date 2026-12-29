#include "read.hpp"
int main(){
    int count[5][2]{},levels[6]{};
    long long nodes=0;
    atlas(cin,[&](int serial,int kind,const Logic& g,const Box& b,Seed s){
        Tree t(Bound(b,N0),g);
        if(!t.excludes(s)) {
            cerr<<"failed at leaf "<<serial<<endl;
            check(false);
        }
        nodes+=t.visits;
        count[kind][b.chart]++;
        levels[s.levels]++;
    });
    for(int k:{2,4})cout<<"type "<<k<<" large-center "<<count[k][0]<<" small-center "<<count[k][1]<<"\n";
    for(int i=1;i<=5;i++)cout<<"depth "<<i<<" leaves "<<levels[i]<<"\n";
    cout<<"verified n >= "<<N0<<" nodes "<<nodes<<"\n";
}
