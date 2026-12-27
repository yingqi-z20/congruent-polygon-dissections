// Sevenfold rotation partner. Exhaust intervals by local Boolean feasibility.
// Input rows from verify_rays.py with outward-rounded bounds at scale 2^30.
#include <array>
#include <algorithm>
#include <limits>
#include <stdexcept>
#include <iostream>
#include <cassert>
#include <cstdint>
#include <cmath>
#include <vector>
using namespace std;
using I=int64_t;
using W=__int128_t;
constexpr I U=I(1)<<30;
inline void need(bool a){if(!a)throw runtime_error("verification error");}
int mod(int j,int m){j%=m;return j<0?j+m:j;}
// Same cosine enclosure as oddsmall/verify_lines.cpp, |error| < 2/U.
I cosine(int j){
    j=mod(j,84);
    if(j>42)j=84-j;
    if(j>21)return -cosine(42-j);
    constexpr I M=I(1)<<40;
    I y=I(W(3141592653589793LL)*j*M/42000000000000000LL);
    I z=I(W(y)*y/M);
    I s=M,c=M;
    for(int k=1;k<=10;k++){
        c=I(W(c)*z/(W(M)*(2*k-1)*(2*k)));
        s+=(k%2?-c:c);
    }
    return s/(M/U);
}
I co[84];
I cs(int j){return co[mod(j,84)];}
I sn(int j){return cs(21-j);}
struct Pt{
    I x=0,y=0,e=0;
    I error()const{return 2*e+3+2*(abs(x)+abs(y))/U;}
    Pt rotate(int j,bool flip=false)const{
        j=mod(j,84);
        I a=cs(j),b=sn(j),r=flip?-y:y;
        if(!j)return {x,r,e};
        return {I((W(x)*a-W(r)*b)/U),I((W(x)*b+W(r)*a)/U),error()};
    }
    Pt operator+(Pt q)const{return{x+q.x,y+q.y,e+q.e};}
    Pt operator-(Pt q)const{return{x-q.x,y-q.y,e+q.e};}
    // 0 strictly out, 1 strictly in, 2 undecided.
    int region()const{
        I z=cs(6),g=error()+2;
        if(max(abs(x),abs(y))>U+e)return 0;
        bool touch=false;
        for(int j=6;j<84;j+=12){
            I f=I((W(x)*cs(j)+W(y)*sn(j))/U);
            if(f>z+g)return 0;
            touch|=f>=z-g;
        }
        return touch?2:1;
    }
};
struct Range{
    I a,b;
    pair<I,I> mul(I l,I r)const{
        W v[]={W(l)*a,W(l)*b,W(r)*a,W(r)*b};
        I lo=I(*min_element(v,v+4)/U)-1,hi=I(*max_element(v,v+4)/U)+1;
        return {(lo+hi)/2,(hi-lo+2)/2};
    }
};
vector<Pt> seeds;
void seedList(){
    for(int j=0;j<84;j++)co[j]=cosine(j);
    for(I len:{U-U/100000,U-U/50})
       for(int h:{0,8,4,12,2,6,10,14,1,3,5,7,9,11,13,15}){
          Pt x{I(W(16*U+(cs(12)-U)*h)*len/(16*U)),I(W(sn(12))*h*len/(16*U)),0};
          seeds.push_back(x);
       }
}
struct Test{
    int job,k,ang[5];Range box[6];Pt delta[3];int passes[3]={};int sites=0;
    long long visits=0;
    bool read(){
        if(!(cin>>job))return false;
        cin>>k;
        for(auto&j:ang){cin>>j;need(0<=j&&j<42);}
        need(2<=k&&k<=4&&ang[0]==0&&ang[1]%6==0&&ang[1]!=0);
        for(auto&v:box){
            cin>>v.a>>v.b;
            need(-1000*U<=v.a&&v.a<=v.b&&v.b<=1000*U);
        }
        need(cin.good());
        return true;
    }
    // Node consists of the seven powers of the distinguished rotation applied to p.
    // Slot 0..2 is a forward step through a third placement, slot 3..5 the inverse.
    int feasible(Pt p,int depth,int back=-1){
        visits++;
        int reg=p.region();
        if(reg==0)return 1;
        if(!depth)return 3;
        // other[j] and self[j] store the admissible values of q_j, and the
        // admissible sums of the three incoming variables (only sums 0 and 1 matter).
        int other[7],self[7];
        for(int j=0;j<7;j++){
            Pt a=p.rotate(2*ang[1]*j);
            int w=3,u=1;
            for(int i=0;i<3;i++){
                bool flip=(i+2>=k);
                int h=ang[2+i]*2;
                if((j||back!=i)&&w!=1){
                    Pt y=a.rotate(h,flip)+delta[i];
                    w&=feasible(y,depth-1,i+3);
                    if(!w)return 0;
                }
                if(j||back!=i+3){
                    Pt x=(a-delta[i]).rotate(flip?h:-h,flip);
                    int mask=feasible(x,depth-1,i);
                    u=((mask&1?u:0)|(mask&2?u*2:0))&3;
                    if(!u)return 0;
                }
            }
            other[j]=w;self[j]=u;
        }
        int ans=0;
        for(int m=(reg==1);m<=1;m++){
            for(int first=0;first<2;first++)if(other[0]&(1<<first)){
                // Dynamic programming on the seven-cycle with q0 prescribed.
                int tail=1<<first;
                for(int j=1;j<7&&tail;j++){
                    int b=0;
                    for(int x=0;x<=m;x++)if(tail&(1<<x))
                      for(int y=0;x+y<=m;y++)if(self[j]&(1<<(m-x-y)))b|=1<<y;
                    tail=b&other[j];
                }
                for(int last=0;first+last<=m;last++)if(tail&(1<<last)){
                    for(int in=0;in<=((back>=3)?1:0);in++){
                        int r=m-first-last-in;
                        if(r>=0&&(self[0]&(1<<r)))ans|=1<<(back>=3?in:first);
                    }
                }
                if(ans==3||(ans&&back<0))return ans;
            }
        }
        return ans;
    }
    bool test(I l,I r,int depth=0){
        for(int i=0;i<3;i++){
            auto [x,g]=box[2*i].mul(l,r);auto [y,h]=box[2*i+1].mul(l,r);
            delta[i]={x,y,max(g,h)};
            if(max(abs(x)-g,abs(y)-h)>2*U)return true;
        }
        int maxd=depth<4?1:2;
        for(int d=1;d<=maxd;d++){
            int n=d==1?32:20;
            for(int j=0;j<n;j++){
                if(!feasible(seeds[j],d)){
                    passes[d]++;
                    return true;
                }
            }
        }
        if(r-l<128||++sites>15000){
            cerr<<"UNCLOSED "<<job<<" "<<l*1./U<<" "<<r*1./U<<" calls "<<visits<<endl;
            return false;
        }
        I mid=(l+r)/2;
        return test(l,mid,depth+1)&&test(mid,r,depth+1);
    }
};
int main(){
    seedList();
    int n=0,fail=0;
    while(true){
        Test t{};
        if(!t.read())break;
        bool ok=t.test(-2*U,2*U);n++;fail+=!ok;
        cout<<t.job<<" "<<ok<<" calls="<<t.visits<<" leaves="<<t.sites+1<<" : ";
        for(int i=1;i<=2;i++)cout<<t.passes[i]<<" ";
        cout<<endl;
    }
    cout<<"lines="<<n<<" failures="<<fail<<endl;
    if(fail||!n||!cin.eof())return 1;
}
