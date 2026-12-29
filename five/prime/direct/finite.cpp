#include "cyclic.hpp"
#include <cstdlib>
constexpr I SCALE=I(1)<<24;
I ceildiv(I x,I y){verify(x>=0&&y>0);return (x+y-1)/y;}
template<class F> int largest(int lo,int hi,F ok){
    while(lo<hi){
        int i=(lo+hi+1)/2;
        if(ok(i))lo=i;else hi=i-1;
    }
    return lo;
}
struct Check:Cyclic{
    int p0,a,b,g;
    I delta,gb,drop;
    I total=0,pass0=0,pass1=0,pass2=0,retry=0,open=0;
    static constexpr int quick=500,full=20000;
    Check(int h,int p0):Cyclic(h),p0(p0){}
    // This code uses z = 2h*T (modulo h). For v=2k+1 use [k,k+1].
    // The two lifts of T differ by half a turn.
    bool y(int v,I lo,I hi,I lower,I gapmin,I neg=0){
        I t=(v*SCALE)/(4*h);
        I err=ceildiv(SCALE,4*h)+1;
        I bro=SCALE/4-ceildiv((8*g<=h?29:43)*lower,100);
        start();
        for(int k=1;k<h;k++)if(I(k)*SCALE<gapmin*h||I(h-k)*SCALE<neg*h)
            for(int u:rows[2*k])if(!cut(u))return false;
        for(int i=0;i<2*h;i++){
            int s=i%2?-1:1;
            I center=I(i/2)*SCALE/h+s*t-(lo+hi)/4;
            I e=err+ceildiv(hi-lo,4)+3;
            I l=(center%SCALE+SCALE)%SCALE;
            if(min(l,SCALE-l)+e<bro&&!cut(i))return false;
        }
        return search();
    }
    bool checkY(int v,int ip,int im){
        // d/p is half the sum of the actual one-sided exclusion lengths.
        I sum=ceildiv((ip+im+1)*SCALE,2*h);
        if(sum+drop<=SCALE)return false;
        if(limit==quick)++pass2;
        for(int u:{v,v+2*h}){
            if(!y(u,0,delta,drop,0))continue;
            // Larger p may be bundled in a single interval.
            constexpr int cap=401;
            I d=min(delta,ceildiv(SCALE,cap));
            I need=max(I(0),SCALE-sum-3*d);
            if(sum+gb+2*d>SCALE&&y(u,need,gb,gb+2*d,max(I(0),SCALE-sum-2*d)))return true;
            for(int n=p0;n<cap;n+=2){
                bool prime=true;
                for(int t=3;t*t<=n;t+=2)if(n%t==0)prime=false;
                if(!prime)continue;
                int J=(g*n)/h-1;
                for(int j=J;j>=0;--j){
                    I D=(n-3)/2-j/2;
                    I lack=ceildiv((n-2*D)*SCALE,n);
                    if(sum+lack<=SCALE)break;
                    auto vertex=[&](int k){
                        return y(u,k*SCALE/n,ceildiv(k*SCALE,n),lack,(k+1)*SCALE/n,k?0:SCALE/n);
                    };
                    if(vertex(j)&&vertex(j%2)){
                        if(limit==full)cout<<"case "<<n<<" j "<<j<<" lift "<<u<<" ";
                        return true;
                    }
                }
            }
        }
        return false;
    }
    void attempt(int budget){
        limit=budget;
        int upper=h/4;
        auto use=[&](int gap){
            g=gap;
            gb=ceildiv(g*SCALE,h);
            delta=min(gb,ceildiv(SCALE,p0));
            drop=gb+2*delta;
        };
        use(upper);
        auto threshold=[&](){return int((2*h*(SCALE-drop))/SCALE);};
        int lower=threshold()-h;
        if(lower>0&&(!x(1,0,lower,false)||!x(-1,0,lower,false)))return;
        if(limit==quick)++pass0;
        use(largest(0,upper,[&](int l){return gap(l);}));
        if(!g)return;
        lower=threshold()-h;
        if(!x(1,0,lower,false)||!x(-1,0,lower,false))return;
        int ip=largest(lower,h,[&](int l){return x(1,0,l,false);});
        if(!x(-1,0,threshold()-ip,false))return;
        int im=largest(threshold()-ip,h,[&](int l){return x(-1,0,l,false);});
        if(ip+im<threshold())return;
        if(limit==quick)++pass1;
        for(int v=1;v<2*h;v+=2){
            int lp=threshold()-im,lm=threshold()-ip;
            if(!x(1,v,lp)||!x(-1,v,lm))continue;
            int L=largest(lp,ip,[&](int l){return x(1,v,l);});
            if(!x(-1,v,threshold()-L))continue;
            int R=largest(threshold()-L,im,[&](int l){return x(-1,v,l);});
            if(!checkY(v,L,R))continue;
            if(limit==quick){
                ++retry;
                attempt(full);
                return;
            }
            ++open;
            cout<<"open "<<h<<" "<<a<<" "<<b<<" g "<<g<<" v "<<v<<" l "<<L<<" "<<R<<"\n";
        }
    }
    bool run(){
        for(a=1;3*a<h;a++)for(b=2*a+1;2*b<h+a;b++){
            if(gcd(h,gcd(a,b))!=1||!((I(a)*b*(b-a))%3))continue;
            if(min({h/gcd(h,a+b),h/gcd(h,2*a-b),h/gcd(h,2*b-a)})<=3)continue;
            ++total;setup(a,b);attempt(quick);
        }
        cout<<"h "<<h<<" triples "<<total<<" prelim "<<pass0<<" gaps "<<pass1<<" pairs "<<pass2<<" retry "<<retry<<" open "<<open<<" queries "<<calls<<" over "<<over<<"\n"<<flush;
        return !open;
    }
};
int main(int argc,char**argv){
    verify(argc==4);
    int first=atoi(argv[1]),last=atoi(argv[2]),n=atoi(argv[3]);
    verify(first>=45&&first<=last&&last<=1000&&n>=23&&n<=100000&&n%2);
    bool ok=true;
    for(int h=first;h<=last;h++)if(h%3==0&&h!=48)ok=Check(h,n).run()&&ok;
    return ok?0:1;
}
