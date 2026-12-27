// 网格试探中每个输入结点的三种非空局部掩码，3^15 个组合。
#include "exact.hpp"
#include "grid.hpp"
int main(){
    Prediction p;
    Space::Mask v;
    int end=1;
    for(int i=0;i<15;i++)end*=3;
    for(int m=0;m<end;m++){
        int k=m;
        for(int &x:v.req){x=1+k%3;k/=3;}
        for(int &x:v.child){x=1+k%3;k/=3;}
        unsigned char result[12];
        bool a=p.fill(v,result);
        must(a==bool(v.local()));
        if(!a)continue;
        for(int j=0;j<12;j++)must(result[j]==v.infer((j+6)%12));
    }
    printf("%d inputs: identical predictions\n",end);
}
