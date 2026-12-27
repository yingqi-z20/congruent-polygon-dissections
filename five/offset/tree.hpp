// 所有推理都在有限树上进行。二十种局部状态的编码与 oddsmall/verify_offset.cpp 一致。
#include <map>
using Word=uint64_t;
struct Mask{
    int a[15]={3,3,3,3,3,3,3,3,3,3,3,3,63,63,63},p[3]={2,2,2};
};
struct Rules{
    int Q[6][4]={},Y[3][4]={},T[3][64]={},mirror[64]={};
    static int flip(int k){return k<12?(k+6)%12:k;}
    static int full(int k){return k<12?3:63;}
    Rules(int beta){
      ck(beta==0||beta==1);
        int count=0;
        int states[4][4]={};
        states[0][0]=1;states[0][3]=2;states[3][0]=4;states[3][3]=8;
        states[1][1]=16;states[2][2]=32;
        for(int i=0;i<64;i++){
            mirror[i]=(i&9)|((i&2)<<1)|((i&4)>>1)|(beta?((i&16)<<1)|((i&32)>>1):(i&48));
            ck(mirror[mirror[i]]==i||mirror[i]>i);
        }
        for(int i=-1;i<3;i++)for(int j=-1;j<3;j++)for(int bits=0;bits<8;bits++){
            if((i<0)!=(j<0))continue;
            int t[3]={};bool ok=true;
            for(int k=0;k<3;k++){
                int target=(bits>>k)&1;
                int a=target-int(i>=0&&i!=k);
                int b=target-int(j>=0&&j!=k);
                if(a<0||b<0){ok=false;break;}
                t[k]=states[(i==k)+2*(j==k)][a+2*b];
                ck(t[k]);
            }
            if(!ok)continue;
            int bit=1<<count++;ck(count<=20);
            for(int k=0;k<3;k++){
                for(int u=0;u<4;u++){
                    if(u&(1<<(i==k)))Q[k][u]|=bit;
                    if(u&(1<<(j==k)))Q[k+3][u]|=bit;
                    if(u&(1<<((bits>>k)&1)))Y[k][u]|=bit;
                }
                for(int u=0;u<64;u++)if(u&t[k])T[k][u]|=bit;
            }
        }
        ck(count==20);
    }
    int local(const Mask& x0)const{
        auto &a=x0.a;
        int z=(1<<20)-1;
        for(int k=0;k<6;k++)z&=Q[k][a[k]];
        for(int k=0;k<3;k++){
            int x=a[6+k],y=a[9+k],p=x0.p[k];
            int zero=x&y&1,one=((x&1)&&(y&2))||((x&2)&&(y&1));
            int m=((p!=1&&zero)||(p!=0&&one))+2*(p!=0&&zero);
            z&=Y[k][m]&T[k][a[12+k]];
        }
        return z;
    }
    int infer(Mask& x0,int back)const{
        int z=local(x0);
        if(!z||back<0)return z?3:0;
        if(back<6)return int(bool(z&Q[back][1]))+2*int(bool(z&Q[back][2]));
        if(back>=12){
            int v=0;
            for(int q=1;q<=32;q*=2)if(z&T[back-12][q])v|=q;
            return mirror[v];
        }
        auto &a=x0.a;
        a[back]=1;int v=local(x0)?1:0;
        a[back]=2;if(local(x0))v|=2;
        a[back]=3;return v;
    }

    struct Obs{Word w;int k,p,l;}; // p=0 外，p=1 内。
    Expr point(const Tab&t,Seed h,Word w,int k)const{
       int n=t.n;
       Expr x;
       if(h.k==-1){
          x.add(0,0,0,h.frac);
          x.add(0,3*n,0,h.len);
       }else{
          x.add(0,12*h.k,0,h.len-h.frac);
          x.add(0,12*h.k+12,0,h.frac);
       }
       x.add(1,6*n);
       int path[DEG],d=0;
       for(Word j=w;j;j/=16){
          ck(d<DEG&&j%16);
          path[d++]=int(j%16)-1;
       }
       while(d){
          int e=path[--d],r=-4*n*(e%3);
          if(e<12){
             int s=(e%6<3?1:-1);
             if(e<6){
                x.turn(0,s);
                x.add(1,r+6*n);
                x.add(2,r,s);
                x.add(3,r+s*3*n,s);
             }else{
                x.turn(0,-s);
                x.add(1,r,-s);
                x.add(2,r+6*n);
                x.add(3,r+s*3*n+6*n);
             }
          }else{
             x.turn(6*n);
             x.add(4,r);
          }
       }
       x.turn(4*n*k);x.add(1);
       return x;
    }
    Cert check(const Tab&t,Seed h,const vector<Obs>& obs)const{
       if(h.k==-1)ck(abs(h.frac)<=3*H&&abs(h.len)<=3*H);
       else ck(0<=h.k&&h.k<t.n&&0<=h.frac&&h.frac<=h.len&&h.len<H);
       map<Word,Mask> m;
       Cert pr;pr.a=t.a;
       for(auto [w,k,p,l]:obs){
          ck(k>=0&&k<3&&(p==0||p==1)&&m[w].p[k]==2);
          m[w].p[k]=p;
          Expr z=point(t,h,w,k);
          if(!p)pr.q.emplace_back(t,z,l);
          else for(int j=0;j<t.n;j++)pr.q.emplace_back(t,z,j,true);
          while(w){w/=16;if(!m.try_emplace(w).second)break;}
       }
       for(auto i=m.rbegin();i!=m.rend();i++){
          Word j=i->first;
          if(!j)break;
          int e=int(j%16)-1;
          m.at(j/16).a[e]=infer(i->second,flip(e));
       }
       ck(!local(m.at(0)));
       return pr;
    }
};

struct Tree: Rules{
    const Gate& g;
    vector<Obs> obs;
    C m[5],t[15];
    double eps;
    Tree(const Gate& x):Rules(x.beta),g(x){}
    void setup(){
       C v=g.v,d=g.v*g.b-g.c;
       m[0]=m[3]=v;m[1]=m[2]=conj(v);
       m[4]=-1.;
       for(int k=0;k<3;k++){
          C r=conj(g.eta[2*k]);
          t[k]=r*d;t[k+3]=r*conj(d);t[k+6]=-conj(v)*t[k];t[k+9]=-v*t[k+3];
          t[k+12]=r*g.e;
       }
    }
    int where(C z,int k)const{
       C x=g.c+g.eta[2*k]*z;
       double m=norm(x);
       if(m<(g.ap-eps)*(g.ap-eps))return 1;
       if(m>(1+eps)*(1+eps))return 0;
       int l;double d=g.top(x,l);
       return d>eps?0:d< -eps?1:2;
    }
    bool ext(C z,int k)const{
       C x=g.c+g.eta[2*k]*z;
       double m=norm(x);
       if(m<(g.ap+eps)*(g.ap+eps))return false;
       if(m>(1+eps)*(1+eps))return true;
       int l;return g.top(x,l)>eps;
    }
    C next(C z,int e)const{return z*m[e/3]+t[e];}
    int leaf(C z,int back)const{
       int k=back%3;
       if(back>=6&&back<12)return ext(z,k)?1:3;
       bool other=ext(z,(k+1)%3)||ext(z,(k+2)%3);
       if(back<6)return other?1:3;
       bool self=ext(z,k);
       return self?(other?1:2+1):(other?4+1:63);
    }
    template<bool R> int visit(C z,int back,int d,Word w=0){
       if(!R&&!d)return leaf(z,back);
       Mask a;
       for(int k=0;k<3;k++)a.p[k]=(!w&&back<0&&k==0)?1:where(z,k);
       if(d&&(a.p[0]||a.p[1]||a.p[2])){
           for(int e=0;e<15;e++)if(e!=back){
              C y=next(z,e);
              int r=d==1?leaf(y,flip(e)):visit<false>(y,flip(e),d-1);
              a.a[e]=r;
              if(!r)break;
           }
       }
       int val=infer(a,back);
       if(R){
          for(int e=0;e<15;e++){
             int r=a.a[e];
             if(r==full(e))continue;
             a.a[e]=full(e);
             if(infer(a,back)!=val){
                a.a[e]=r;
                int h=visit<true>(next(z,e),flip(e),d-1,16*w+e+1);
                ck(h==r);
             }
          }
          for(int k=0;k<3;k++){
             int p=a.p[k];
             if(p==2)continue;
             a.p[k]=2;
             if(infer(a,back)==val)continue;
             a.p[k]=p;
             int l=-1;
             if(p==0)g.top(g.c+g.eta[2*k]*z,l);
             obs.push_back({w,k,p,l});
          }
       }
       return val;
    }
    bool trySeed(Seed h,int d,double margin){
       eps=margin;
       C z=g.p0[h.k]*(double(h.len)/H+double(h.frac)/H*(g.u-1.))-g.c;
       if(visit<false>(z,-1,d))return false;
       obs.clear();
       ck(!visit<true>(z,-1,d));
       return true;
    }
};
