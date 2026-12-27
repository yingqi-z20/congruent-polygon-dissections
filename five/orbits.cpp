// Necessary local tests for the last rotation-partner families. n odd, 7<=n<=47.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using I=int64_t;
using W=__int128_t;
constexpr I U=I(1)<<31;
constexpr int K=48; // max n plus 1
void need(bool v){if(!v)throw runtime_error("incomplete verification");}
int mod(int i,int n){return (i%n+n)%n;}
struct Cx{I x,y;};
I cosval(int j,int n){
    j=mod(j,12*n);
    if(j>6*n)j=12*n-j;
    if(j>3*n)return -cosval(6*n-j,n);
    const I M=1024*U;
    I x=I(W(j)*M*3141592653589793LL/(W(6*n)*1000000000000000LL));
    I z=I(W(x)*x/M);
    I s=M,c=M;
    for(int k=1;k<=10;k++){
        c=I(W(c)*z/(W(M)*(2*k-1)*(2*k)));
        s+=(k%2?-c:c);
    }
    return s/(M/U);
}
struct Pt{
    I x,y,e;
    I err()const{return 2*e+3+2*(abs(x)+abs(y))/U;}
    Pt rot(Cx u)const{
        return {I((W(u.x)*x-W(u.y)*y)/U),I((W(u.y)*x+W(u.x)*y)/U),err()};
    }
    Pt turn(Cx u,I center)const{
        Pt q=Pt{x-center,y,e}.rot(u);
        q.x+=center;
        return q;
    }
};
// A state is (Q(z),Q(Sz),Y(z)) encoded 2*a+b+y, and must have a,b<=y.
int A[]={0,0,0,1,1},B[]={0,0,1,0,1},Y[]={0,1,1,1,1};
using Word=uint16_t;
Word hop[32][16];  // next states for the four pairs (previous a,current b).

struct Logic{
    vector<array<int,6>> allow;
    Word step[6][32]={},start[5]={};
    Logic(int k){
        for(int bit=0;bit<4096;bit++){
            auto a=[&](int j){return (bit>>mod(j,6))&1;};
            auto b=[&](int j){return (bit>>(6+mod(j,6)))&1;};
            array<int,6> v{};
            bool good=true;
            for(int j=0;j<6;j++){
                int p=a(j),q=b(j);
                if(k==0){p+=a(j-1)+a(j-2);q+=b(j+1)+b(j+2);}
                if(k==1){p+=a(j-1)+a(j+1);q+=b(j-1)+b(j+1);}
                if(k==2){p+=a(j-2)+b(j+1);q+=b(j+2)+a(j-1);}
                if(k==3){p+=b(j-1)+b(j+1);q+=a(j-1)+a(j+1);}
                if(p>1||p!=q){good=false;break;}
                v[j]=2*a(j)+b(j)+p;
            }
            if(good)allow.push_back(v);
        }
        need(allow.size()==16);
        for(int i=0;i<16;i++){
            const auto v=allow[i];
            for(int j=0;j<6;j++)for(int mask=0;mask<32;mask++)
                if(mask&(1<<v[j]))step[j][mask]|=1u<<i;
            start[v[0]]|=1u<<i;
        }
    }
};
void initialize(){
    for(int mask=0;mask<32;mask++)for(int u=0;u<16;u++)
      for(int h=0;h<4;h++)if((u>>h)&1)
        for(int i=0;i<5;i++)if((mask>>i)&1){
            int t=1-Y[i]-h/2;
            if(B[i]==h%2&&t>=0)hop[mask][u]|=1u<<(2*A[i]+t);
        }
}
int cycle(int n,const int*m,bool outside){
    int ans=0;
    if(outside){
        bool all0=true;
        for(int j=1;j<n;j++)if(!(m[j]&1)){all0=false;break;}
        if(all0)ans=1;
    }
    Word f[4]={1,2,4,8};
    for(int j=1;j<n;j++){
        for(int i=0;i<4;i++)f[i]=hop[m[j]][f[i]];
        if(!(f[0]|f[1]|f[2]|f[3]))return ans;
    }
    for(int i=0;i<5;i++)for(int last=0;last+Y[i]<=1;last++){
        int first=2*A[i]+(1-last-Y[i]);
        if((f[first]>>(last*2+B[i]))&1)ans|=1<<i;
    }
    return ans;
}

struct Board{
    int n,r,k,maxdepth=0;
    Cx rots[K],norms[K],six[6];
    I apothem;
    Logic cfg;
    vector<Pt> seeds;
    I val=0,rad=0;
    long long visits=0;
    Board(int n,int r,int k):n(n),r(r),k(k),cfg(k){
        need(n>=7&&n<K&&gcd(n,30)==1&&0<r&&r<n&&gcd(r,n)==1&&0<=k&&k<4);
        auto Z=[&](int j)->Cx{return {cosval(j,n),cosval(3*n-j,n)};};
        apothem=cosval(6,n);
        for(int j=0;j<n;j++){
            rots[j]=Z(12*j*r);
            norms[j]=Z(12*j+6);
        }
        for(int h=0;h<6;h++)six[h]=Z(2*n*h);
        Cx v=Z(12);
        for(I a:{U-U/1000000,U*99/100,U*9/10,U*6/10,U/5})
          for(int h:{0,4,2,1,3}){
            I x=I(W(a)*(8*U+(v.x-U)*h)/(8*U));
            I y=I(W(a)*v.y*h/(8*U));
            seeds.push_back(Pt{x,y,0});
          }
        seeds.push_back(Pt{0,0,0});
    }
    int region(Pt v,int d)const{
        v.e+=2*d*rad;
        if(max(abs(v.x),abs(v.y))>U+v.e)return 0;
        I err=v.err()+2;
        if(abs(v.x)+abs(v.y)+err<apothem)return 1;
        bool border=false;
        for(int j=0;j<n;j++){
            I d=I((W(v.x)*norms[j].x+W(v.y)*norms[j].y)/U)-apothem;
            if(d>err)return 0;
            if(d>=-err)border=true;
        }
        return border?2:1;
    }
    int from6(Pt v,int depth){
        Word remain=65535;
        for(int h:{3,2,4,1,5}){
            int w=fromN(v.turn(six[h],val),depth-1);
            remain&=cfg.step[h][w];
            if(!remain)return 0;
        }
        int ans=0;
        for(int st=0;st<5;st++)if(remain&cfg.start[st])ans|=1<<st;
        return ans;
    }
    int fromN(Pt v,int depth,bool root=false){
        visits++;
        int reg=region(v,maxdepth-depth);
        if(!reg)return 1;
        if(!depth)return 31;
        int m[K];
        for(int j=1;j<n;j++){
            m[j]=from6(v.rot(rots[j]),depth);
            if(!m[j])return 0;
        }
        int out=cycle(n,m,reg==2);
        if(!root||!out)return out;
        return out&from6(v,depth);
    }
};
int main(){
    initialize();
    int cnt=0;
    I leaves=0;
    long long cost=0;
    for(int n:{11,13,17,19,23,29})for(int r=1;r<n;r++)for(int k:{0,2}){
        Board b(n,r,k);
        I last=-2*U;
        while(last<2*U){
            I l,h;
            int nn,rr,kk,d,j;
            need(bool(cin>>nn>>rr>>kk>>l>>h>>d>>j));
            need(nn==n&&rr==r&&kk==k&&l==last&&l<h&&h<=2*U);
            need(d>=1&&d<=3&&j>=0&&j<int(b.seeds.size()));
            b.val=(l+h)/2;b.rad=(h-l+1)/2;b.maxdepth=d;
            need(!b.fromN(b.seeds[j],d,true));
            last=h;leaves++;
        }
        cost+=b.visits;
        cnt++;
    }
    cin>>ws;
    need(cin.eof()&&cnt==212&&leaves==18576);
    cout<<"covered "<<cnt<<" patterns "<<leaves<<" intervals "<<cost<<" nodes"<<endl;
}
