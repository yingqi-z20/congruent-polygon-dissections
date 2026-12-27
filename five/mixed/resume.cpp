// 对已经报告的某一行或多行重新作局部必要条件检查。只读取标准输入。
#define main original_scan_entry
#include "verify.cpp"
#undef main
#include <iostream>
#include <sstream>
#include <string>
int main(int argc,char**argv) {
    ck(argc>=4 && argc<=6);
    int m=atoi(argv[1]),d=atoi(argv[2]);
    Verify v(m,d);
    I n=atoi(argv[3]);ck(n>0&&n<=F/4);v.limit=F/n;
    if(argc>=5)v.R=atoi(argv[4]);
    if(argc>=6)v.filter=atoi(argv[5]);
    ck(v.R>=2&&v.R<=24&&v.filter>=3&&v.filter<=24);
    string line;
    int jobs=0;
    while(getline(cin,line)){
        istringstream r(line); string tag;
        if(!(r>>tag)||tag!="open")continue;
        int dim;I gap;
        ck(bool(r>>dim>>gap)&&dim>=0&&dim<=2&&gap>0&&gap<=N);
        Region region;
        while(r>>tag&&tag!="T"){
            I x=stoll(tag),y,h;
            ck(bool(r>>y>>h)&&x>=0&&x<(I(1)<<52)&&y>=x&&h>0&&Z(x)+y<=Z(11)*h);
            region.v.push_back({x,y,h});
        }
        ck(tag=="T"&&region.dim()==dim);
        Bands bands;
        I a,b;
        while(r>>a){
            ck(bool(r>>b)&&0<=a&&a<b&&b<=N);
            bands.push_back({a,b});
        }
        ck(r.eof()&&!bands.empty());
        v.go(region,bands,0);
        ++jobs;
    }
    ck(jobs>0);
    printf("subset m=%d d=%d jobs %d blocks %lld trials %lld open %lld cpu %.2f\n",
            m,d,jobs,v.blocks,v.trials,v.open,v.cpu());
    return v.open?1:0;
}
