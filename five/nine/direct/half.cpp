#include "halfgrid.hpp"
#include <random>
#include <memory>
#include <deque>
#include <string>
using namespace half;
struct Cover {
    Finder f;
    vector<Point> seeds;
    deque<pair<Point,int>> recent;
    deque<Cert> bank;
    unique_ptr<Trig> tr;
    I leaves=0,added=0,steps=0;
    int depth=11,stop=64,verbose=0;
    Cover(){
        for(int i:{0,8,4,12,2,14,6,10,1,15,7,9,3,13,5,11})
            for(int j=0;j<3;j++){
                C z=polar(double(H-256),j*2*pi/9)*(1.+i/16.*(polar(1.,2*pi/9)-1.));
                seeds.push_back({lround(real(z)),lround(imag(z))});
            }
        mt19937_64 gen{435678};
        for(int k=0;k<2400;k++){
            double a=double(gen()%100000+1)/1e5;
            double b=double(gen()%100000)/1e5;
            C z=polar(H*(k%2?sqrt(a):.7+.3*a),2*pi/3*b);
            seeds.push_back({lround(real(z)),lround(imag(z))});
        }
    }
    bool known(const Box& b){
        for(size_t i=0;i<bank.size();i++)if(bank[i].covers(b)){
            if(i)swap(bank[i],bank[0]);
            return true;
        }
        return false;
    }
    void save(Point p,int d,Cert h){
        if(d>=3&&d<=6){recent.emplace_front(p,d);if(recent.size()>24)recent.pop_back();}
        bank.push_front(std::move(h));if(bank.size()>192)bank.pop_back();
        added++;
    }
    int trial(const Box& b,const Box& q,Point z,int d){
        if(!f.search(z,d))return 0;
        Cert r;
        if(!tr||tr->a!=b.m[2])tr.reset(new Trig(b.m[2]));
        if(!r.make(*tr,z,f.obs,q))return 0;
        bool ok=r.covers(b);save(z,d,std::move(r));
        return ok?2:1;
    }
    int space(const Box& b,const Box& q,I w){
        int maxN=w>H/300?40:w>H/600?64:w>H/1500?96:w>H/4000?160:w>H/10000?240:w>H/30000?360:640;
        for(int n:{24,40,64,96,128,160,200,240,300,360,440,520,640}){
            if(n>maxN)break;
            Grid a(f);int count=0,l=0;I best=0;Cert win;
            a.go(n,depth,.75/n,300,[&](Point p,int d){
                Cert h;
                if(!tr||tr->a!=b.m[2])tr.reset(new Trig(b.m[2]));
                if(!h.make(*tr,p,f.obs,q))return false;
                I lo=1,hi=H/4;
                while(hi-lo>1){
                    I j=(hi+lo)/2;
                    Box z=b;z.d={j,j,j};
                    if(h.covers(z))lo=j;else hi=j;
                }
                if(lo>best)win=std::move(h),best=lo,l=d;
                return ++count>=22||best>max(w*5,H/360);
            });
            if(best){
                bool ok=win.covers(b);auto z=win.seed;save(z,l,std::move(win));return ok?2:1;
            }
        }
        return 0;
    }
    bool trybox(const Box& b,I w){
        if(b.m[1]-b.d[1]>b.m[0]+b.d[0])return true;
        if(known(b))return true;
        Box q=b;
        if(w>H/4096)for(auto& x:q.d)x/=w>H/120?6:4;
        if(known(q))return false;
        double eps=min(.09,double(w)/H);
        f.start(double(b.m[0])/H,double(b.m[1])/H,double(b.m[2])/H,eps*1.3);
        if(w<H/90)for(auto it:recent){
            if(it.second>5)continue;
            if(int k=trial(b,q,it.first,it.second))return k==2;
        }
        for(int j=0;j<2;j++){
            f.eps=eps*(j?.22:1.);
            for(int d=1;d<=4;d++){
                if(w>H/(6*d)&&d>1)break;
                int num=d==1?9:d==2?24:d==3?42:20;
                for(int i=0;i<num;i++)if(int k=trial(b,q,seeds[i],d))return k==2;
            }
        }
        if(w<H/80)if(int k=space(b,q,w))return k==2;
        if(w<H/1500){
            f.eps=eps*.1;
            for(int j=0;j<1200;j++)if(int k=trial(b,q,seeds[j],5))return k==2;
        }
        return false;
    }
    void show(const Box& b,I w){
        fprintf(stderr,"boxes %lld w %lld certs %lld at %.9f %.9f %.9f cpu %.2f\n",
          (long long)leaves,(long long)w,(long long)added,double(b.m[0])/H,double(b.m[1])/H,double(b.m[2])/H,double(clock())/CLOCKS_PER_SEC);
    }
    void visit(Box b){
        int i=int(max_element(b.d.begin(),b.d.end())-b.d.begin());I w=b.d[i];
        steps++;
        if(verbose&&steps%20000==0)show(b,w);
        if(trybox(b,w)){leaves++;return;}
        if(w<=stop||w%2!=0){show(b,w);throw logic_error("unresolved");}
        b.d[i]/=2;
        b.m[i]-=b.d[i];visit(b);b.m[i]+=2*b.d[i];visit(b);
    }
};
int main(int argc,char**argv){
    must(argc<=7);
    int m=argc>1?atoi(argv[1]):16,lo=argc>2?atoi(argv[2]):0,hi=argc>3?atoi(argv[3]):(argc>2?lo+1:m),dep=argc>4?atoi(argv[4]):11;
    must(m>0&&m<=H/4&&H%(4*m)==0&&0<=lo&&lo<hi&&hi<=m&&dep>=1&&dep<=MAXD);
    for(int i=lo;i<hi;i++){
        Cover c;c.depth=dep;c.verbose=argc>5?atoi(argv[5]):0;
        if(argc>6)c.stop=atoi(argv[6]);
        auto start=clock();
        try{c.visit({{H,H,(2*i+1)*H/(4*m)},{H,H,H/(4*m)}});}
        catch(exception& e){fprintf(stderr,"%s band %d/%d\n",e.what(),i,m);return 1;}
        printf("band %d/%d leaves %lld certs %lld cpu %.3f\n",i,m,(long long)c.leaves,(long long)c.added,double(clock()-start)/CLOCKS_PER_SEC);
        fflush(stdout);
    }
}
