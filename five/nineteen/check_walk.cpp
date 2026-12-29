// Exercise exactly the transition graph from walk.hpp, independently of
// the geometric filters, on the line assignments of check_mixed.py.
#include "walk.hpp"
#include <iostream>

int main() {
    int a,b,length,na,rows=0,dropped=0;
    while(std::cin>>a>>b>>length>>na){
        int D=a+b;
        vector<int> p(length),m(length);
        for(auto *v:{&p,&m})for(int i=0;i<na;i++){
            int k;
            ck(bool(std::cin>>k)&&k>=0&&k<length);
            (*v)[k]=1;
        }
        Walk w;
        w.depth=Walk::DEPTH;w.enabled=true;
        Walk::Bits root=0;
        for(int t=-w.depth;t<=w.depth;t++){
            for(int k=0;k<48;k++){
                int l=k-Walk::OFFSET;
                int s=length-1+t*a-l*D;
                if(s<0||s>=length)continue;
                auto& z=w.slot(t,k);z.s={s,s};
                w.legal[Walk::DEPTH+t]|=Walk::bit(k);
                if(!t&&(p[s]||m[s]||(s>=a&&p[s-a])||(s+b<length&&p[s+b])))
                    root|=Walk::bit(k);
            }
        }
        ck(Walk::balanced(root)&&bool(root&Walk::bit(Walk::OFFSET)));
        int left=w.build(0,-1,root),right=w.build(0,1,root);
        ck(left>=0&&right>=0);
        w.roots.emplace_back(left,right);
        auto allow=[&](Arc s,int e){ck(s.l==s.r);return (e>0?p:m)[s.l]!=0;};
        ck(w.run(allow));
        // The uppermost row needs P_{-a} and M_{-b}. Test both deletions.
        for(int* z:{&p[length-1-a],&m[length-1-b]}){
            ck(*z==1);*z=0;ck(!w.run(allow));*z=1;++dropped;
        }
        ck(w.run(allow));++rows;
    }
    ck(std::cin.eof()&&rows>0);
    std::cout<<"line assignments "<<rows<<" forced-column deletions "<<dropped<<" verified\n";
}
