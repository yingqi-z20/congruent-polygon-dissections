// 只对两只已定位的小盒重放完整证书，不做浮点搜索，也不声称覆盖其余参数。
#include "exact.hpp"
#include <iostream>
#include <string>

int main(){
    auto tag=[](const string& expected){
        string s;
        must(bool(cin>>s)&&s==expected);
    };
    array<array<I,4>,2> centers{{
        {-73760,445560,1089824,875888},
        {-73760,463560,1114080,1081008}
    }};
    for(auto center:centers){
        tag("n");tag("19");tag("H");tag(to_string(H));tag("centre");
        Box b{center,{32,24,32,16}};
        for(auto a:b.m)tag(to_string(a));
        tag("halfwidths");for(auto a:b.d)tag(to_string(a));
        Point seed;
        tag("seed");must(bool(cin>>seed.x>>seed.y));
        must(-H<=seed.x&&seed.x<=H&&-H<=seed.y&&seed.y<=H);
        tag("depth");tag("10");
        int count;tag("observations");must(bool(cin>>count)&&count>0&&count<=1000);
        vector<Obs> v(count);
        int depth=0;
        for(auto& r:v){
            must(bool(cin>>hex>>r.id>>dec>>r.k>>r.need>>r.plane));
            int n=0;
            for(K x=r.id;x;x/=16)++n;
            depth=max(depth,n);
        }
        must(depth==10);
        Trig table(19,b.m[3]);
        Cert proof;
        must(proof.make(table,seed,v,b));
        cout<<"v = "<<center[3]<<"/"<<H<<", observations "<<count
            <<", depth "<<depth<<", full box verified\n";
    }
    cin>>ws;
    must(cin.eof());
}
