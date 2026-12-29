// Bounds for the separate Python recheck. Every bound is tested again there.
#include "read.hpp"
int main(){
    atlas(cin,[](int id,int,const Logic& g,const Box& b,Seed s){
        for(int n:{31,61,121,241,N0}) {
            if(Tree(Bound(b,n),g).excludes(s)){
                cout<<id<<" "<<n<<"\n";
                return;
            }
        }
        check(false);
    });
}
