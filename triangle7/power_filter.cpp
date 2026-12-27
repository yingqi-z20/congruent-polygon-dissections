// Exact enumeration for power.md. No external libraries.
// Compile without NDEBUG, then pipe stdout to power_certificate.py.
#include "power_moments.h"
#ifdef NDEBUG
#error Keep assertions enabled for this certificate
#endif
struct Proof{
    int id;
    Symmetry sym;
    FirstOrder top;
    Step lower;
    Moments moments;
    set<Point> base;
    void init(int i){
        id=i;
        sym.init(profiles[i]);
        top.build(profiles[i],0,3);
        lower.build(profiles[i],1,6);
        moments.init(profiles[i],top.T);
        base.insert(Point{});
    }
    void emit(char kind,int q,const Point&v,int slope){
        cout<<kind<<" "<<id<<" "<<q<<" "<<slope;
        for(auto&w:v)for(int a:w)cout<<" "<<a;
        cout<<"\n";
    }
    void level(int q){
        set<Point> next,finals;
        long long pairs=0,proper=0,passed=0;
        for(auto&v:base){
            top.prepare(q,v,false);
            lower.prepare(q,v,true);
            auto X=top.options(0),Y=top.options(1);
            for(auto&x:X)for(auto&y:Y){
                if(!top.join(x,y))continue;
                Point t=top.lift(x,y);
                if(t==Point{})continue;
                pairs++;
                auto reduce=[&](){return q==343?t:sym.canonical(t,7*q);};
                if(!(q==343&&x.fixed&&y.fixed)&&lower.direct(x.digit,y.digit)){
                    proper++;
                    next.insert(reduce());
                }
                if(q>1&&t[0]!=V{}&&t[1]!=V{}&&top.test(x,y,t)){
                    passed++;
                    finals.insert(reduce());
                }
            }
        }
        int m=7*q;
        cerr<<"p="<<id<<" q="<<m<<" before moments: "
            <<pairs<<" joins, lower "<<proper<<"/"<<next.size()
            <<", final "<<passed<<"/"<<finals.size()
            <<" ("<<double(clock())/CLOCKS_PER_SEC<<" s)\n";
        base.clear();
        auto report=[&](const char*phase,size_t n){
            cerr<<"p="<<id<<" q="<<m<<" "<<phase<<": "
                <<moments.tests<<" partitions, "<<moments.miss<<" not closed, "
                <<n<<" residual data, "<<moments.overflows<<" wide ("<<double(clock())/CLOCKS_PER_SEC<<" s)\n";
            moments.tests=moments.miss=moments.overflows=0;moments.cache.clear();
        };
        for(auto&v:next)if(!moments.reject(top.T,v,m,0)){
            base.insert(v);
            if(m==343)emit('S',m,v,0);
        }
        report("lower",base.size());
        if(m==2401)assert(base.empty());
        int z=0;
        for(auto&v:finals)for(int slope:{1,3})
            if(!moments.reject(top.T,v,m,slope)){
                emit('P',m,v,slope);
                z++;
            }
        if(q>1)report("final",z);
        cout.flush();
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    for(int i=0;i<2;i++){
        Proof proof;proof.init(i);
        for(int q:{1,7,49,343})proof.level(q);
    }
    cout<<"complete\n";
}
