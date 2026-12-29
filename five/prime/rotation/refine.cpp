// Find supplementary trees at the rational angles below the uniform cutoff.
#include "small.hpp"
#include <deque>
#include <string>
struct Maker {
    const Logic& g;
    Fixed a;
    deque<Seed>& recent;
    int bad=0,hits=0;
    bool tryone(const Box& b,Seed& original,int effort) {
        Bound q=a.range(b);
        if(q.rmin>q.rmax||q.cmin>q.cmax){original={};return true;}
        Tree t(q,g);
        auto exact=[&](Seed p){
            if(!t.excludes(a.adjust(p)))return false;
            original=p;return true;
        };
        auto probe=[&](int ph,I d){
            Seed p=original;p.phase=ph;p.depth=d;
            return d<=5*U&&exact(p);
        };
        if(probe(1,original.depth))return true;
        I r=q.rmax+q.cmax*(q.rmax+1)/U*(q.rmax+1)/U+U/1250;
        if(probe(0,r)||probe(1,U/500))return true;
        for(int j:{1,-1,2,-2,3,-3}) {
            if(original.levels>2)break;
            Seed u=original;u.phase=1;u.depth=U/1000;
            u.angle=(u.angle+j*(TURN/a.n)+TURN)%TURN;
            if(exact(u))return true;
        }
        for(int i=0;i<min(16,int(recent.size()));i++)
            if(exact(recent[i])){swap(recent[i],recent[0]);return true;}
        auto radial=[&](Seed p,int count,I cap) {
            auto at=[&](I d){
                if(d<=0||d>5*U||d*q.cmin>=2*U*U)return false;
                t.s.depth=d;t.visits=0;
                if(t.chain({{0,0,0,0},0,0},p.levels,true))return false;
                p.depth=d;original=p;return true;
            };
            t.prepare(a.adjust(p));
            if(at(p.phase?U/500:r))return true;
            if(p.levels==1)return false;
            if(at(original.depth))return true;
            if(!count) {
                for(int j=1;j<=8;j++)if(at(original.depth+j*U/50)||at(original.depth-j*U/50))return true;
                return false;
            }
            for(int k:{72,81,165,27,119,156,171,113,66,31,14,90,225})
                if(at(k*U/100))return true;
            for(int k=0;k<count;k++)if(at(cap*(2*k+1)/(2*count)))return true;
            return false;
        };
        if(original.levels>=2)for(int ph:{1,0}) {
            Seed p=original;p.phase=ph;
            if(radial(p,0,0))return true;
        }
        auto grid=[&](int d,int w,int ph,int step,int count){
            I prev=TURN;
            for(int j=0;j<360;j+=step){
                Seed p{j*F/2,U/500,ph,d,w};
                auto u=a.adjust(p);
                if(u.angle==prev)continue;
                prev=u.angle;
                if(radial(p,count,11*U/4))return true;
            }
            return false;
        };
        if(grid(1,5,1,4,0))return true;
        if(grid(2,3,1,16,14))return true;
        if(!effort)return false;
        if(grid(2,3,0,16,14))return true;
        if(grid(3,2,1,14,16))return true;
        if(grid(3,2,0,12,15))return true;
        if(effort==1)return false;
        if(grid(2,4,1,2,50))return true;
        if(grid(4,1,1,7,28))return true;
        return grid(3,3,1,6,31);
    }
    void tree(int id,Box b,Seed s,int l=0) {
        I size=b.b-b.a;
        Seed used=s;
        if(tryone(b,used,size>U/12?0:size>U/128?1:2)) {
            hits++;
            if(used.angle!=s.angle||used.levels!=s.levels) {
                recent.push_front(used);
                if(recent.size()>28)recent.pop_back();
            }
            cout<<"S "<<used.angle<<" "<<used.depth<<" "<<used.phase<<" "<<used.levels<<" "<<used.width<<"\n";
            return;
        }
        if(size<=U/256||l>=14) {
            if(bad<3)cerr<<"unverified "<<id<<" n "<<a.n<<" b "<<a.b<<" e "<<a.e<<" chart "<<b.chart<<" "<<b.a<<" "<<b.b<<endl;
            cout<<"?\n";bad++;
            return;
        }
        auto [p,q]=b.halves(1);cout<<"1\n";
        tree(id,p,s,l+1);
        tree(id,q,s,l+1);
    }
};
int main() {
    deque<Seed> recent;
    int last=0,leaves=0,errors=0;
    exceptions(cin,[&](int id,int type,const Logic& g,const Box& b,Seed s,Fixed a) {
        if(id/200!=last) {
            last=id/200;
            cerr<<"through "<<id<<" leaves "<<leaves<<" open "<<errors<<endl;
        }
        Maker m{g,a,recent};
        cout<<id<<" "<<type<<" "<<a.n<<" "<<a.b<<" "<<a.e<<"\n";
        m.tree(id,b,s);leaves+=m.hits;errors+=m.bad;
    });
    cerr<<"extra leaves "<<leaves<<" open "<<errors<<endl;
    return errors?2:0;
}
