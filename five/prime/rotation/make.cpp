// Discovery only. verify.cpp recomputes every inclusion without using the search.
#include "core.hpp"
#include <vector>
#include <deque>
#include <iomanip>
#include <cmath>
#include <ctime>
struct Search {
    int n,type;
    Logic g;
    deque<Seed> recent;
    unsigned long long trials=0,visits=0;
    int leaves=0,open=0;
    Search(int lower,int kind):n(lower),type(kind),g(kind){}
    bool known(const Box& b,Seed& s,int count) {
        Tree t(Bound(b,n),g);
        for(int i=0;i<min(count,int(recent.size()));i++){
            trials++;
            bool success=t.excludes(recent[i]);
            visits+=t.visits;
            if(success){s=recent[i];if(i)swap(recent[0],recent[i]);return true;}
        }
        return false;
    }
    bool discover(const Box& b,Seed& s,int level) {
        Bound bound(b,n);
        Tree t(bound,g);
        auto probe=[&](int d,int width,int phase,int step,int count,int radius) {
            // Put promising directions first; this affects only the run time.
            vector<int> ang={0,60,180,30,26,24,90,120,210,150,300,330,18,12,6,44,55};
            for(int a=0;a<360;a+=step)ang.push_back(a);
            for(int a:ang) {
                t.prepare({a*F/2,0,phase,d,width});
                auto one=[&](I r) {
                    if(r<0||r>5*U||r*bound.cmin>U*U*2)return false;
                    t.s.depth=r;t.visits=0;trials++;
                    unsigned v=t.chain({{0,0,0,0},0,0},d,true);
                    visits+=t.visits;
                    if(v)return false;
                    s=t.s; return true;
                };
                I u=phase?0:bound.rmax;
                I start=u+up(bound.cmax*(u+1)/U*(u+1),U)+U/1250;
                if(one(start))return true;
                if(d==1)continue;
                for(int k:{72,81,165,27,119,156,171,113,66,31,14,90,225})
                    if(one(k*U/100))return true;
                for(int j=0;j<count;j++)if(one(I(radius)*U*(2*j+1)/(200*count)))return true;
            }
            return false;
        };
        for(int pass=0;pass<2;pass++) {
            int ph=b.chart^(pass==1);
            if(pass&&(b.chart==0||bound.rmax>U/2))break;
            if(probe(1,5,ph,6,0,0))return true;
        }
        if(level<=1)return false;
        if(probe(2,3,b.chart,12,14,225))return true;
        if(level<=2)return false;
        if(b.chart&&bound.rmax<U/2&&probe(2,3,0,12,14,225))return true;
        if(b.l<=185*F&&b.r>=175*F&&probe(4,1,0,16,19,200))return true;
        if(probe(3,2,b.chart,12,16,222))return true;
        if(level<=3)return false;
        if(b.chart&&bound.rmax<U/2&&probe(3,2,0,16,18,205))return true;
        if(probe(2,4,b.chart,3,60,300))return true;
        if(probe(4,1,b.chart,8,30,240))return true;
        if(level<=4)return false;
        if(probe(3,3,b.chart,5,44,270))return true;
        if(probe(4,1,0,3,90,300))return true;
        if(probe(3,2,0,4,46,240))return true;
        return false;
    }
    void save(Seed s) {
        cout<<"S "<<s.angle<<" "<<s.depth<<" "<<s.phase<<" "<<s.levels<<" "<<s.width<<"\n";
        leaves++;
    }
    void tree(Box b,int depth=0) {
        if(depth>48)throw logic_error("depth");
        I a=b.r-b.l,h=b.b-b.a;
        bool narrow=(a<=F/4 && h<=U/64);
        bool tiny=(a<=F/32 && h<=U/256);
        Seed s;
        if(known(b,s,narrow?10:5)) {save(s);return;}
        if(narrow&&discover(b,s,tiny?4:3)) {
            recent.push_front(s);if(recent.size()>60)recent.pop_back();save(s);return;
        }
        int split=a*U >= h*F*12 ? 0:1;
        if(a>10*F)split=0;
        bool tried=false,success=false;
        if(a<=18*F) {
            int lv=a>6*F?1:a>F?2:!narrow?3:!tiny?4:5;
            Box q=b;
            auto shrink=[](I& x,I& y,I lim){
                I p=(x+y)/2,w=min(lim,(y-x)/8);
                x=p-w;y=p+w;
            };
            shrink(q.l,q.r,F/6);shrink(q.a,q.b,U/80);
            tried=true;
            success=(!narrow&&known(q,s,16))||discover(q,s,lv);
            if(!success&&tiny) {
                q.l=q.r=(b.l+b.r)/2; q.a=q.b=(b.a+b.b)/2;
                success=discover(q,s,5);
            }
            if(success) {
                recent.push_front(s);if(recent.size()>60)recent.pop_back();
                Tree c(Bound(b,n),g);
                if(c.excludes(s)){save(s);return;}
                Box p=b;p.a=q.a;p.b=q.b;
                Box f=b;f.l=q.l;f.r=q.r;
                bool horiz=Tree(Bound(p,n),g).excludes(s);
                bool vert=Tree(Bound(f,n),g).excludes(s);
                if(horiz!=vert)split=horiz?1:0;
            } else if(lv<=2 || a>=F*2)split=0;
        }
        if((tiny&&tried&&!success)||(a<=F/1024&&h<=U/4096)) {
            if(discover(b,s,5)){save(s);return;}
            cout<<"? "<<b.l<<" "<<b.r<<" "<<b.a<<" "<<b.b<<"\n";open++;
            if(open<=8||open%100==0)cerr<<"open "<<open<<" at "<<b.l/double(F)<<" "<<b.r/double(F)<<" "<<b.a/double(U)<<" "<<b.b/double(U)<<"\n";
            return;
        }
        if(h<2)split=0;
        if(a<2)split=1;
        auto [p,q]=b.halves(split);
        cout<<split<<"\n";
        tree(p,depth+1);
        tree(q,depth+1);
    }
};
int main(int argc,char**argv){
    check(argc==6);
    int n=atoi(argv[1]),type=atoi(argv[2]),chart=atoi(argv[3]),l=atoi(argv[4]),r=atoi(argv[5]);
    check(0<=l&&l<r&&r<=360);
    Search s(n,type);
    cout<<n<<" "<<type<<" "<<chart<<" "<<l<<" "<<r<<"\n";
    for(int i=l;i<r;i++) {
        s.tree({i*F,(i+1)*F,chart?0:CUT,2*U,chart});
        if((i+1)%10==0||i+1==r) {
            cout.flush();
            cerr<<i+1<<" deg "<<s.leaves<<" leaves "<<s.open<<" open "<<s.trials<<" trials "<<s.visits<<" nodes "<<clock()*1./CLOCKS_PER_SEC<<" s"<<endl;
        }
    }
    return s.open?2:0;
}
