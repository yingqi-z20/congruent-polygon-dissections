// A stand-alone verifier for n=11. No includes or search routines from h3/.
// Read h3tree.txt on stdin. See 计算复核.md for the stream grammar and bounds.
#include "fourbox.hpp"

namespace {
constexpr Frame frame{3,1};
// Enumerate all 9 + 27 rows, first for L=1, then L=0.
// Positions 0..11 are q+,q-,w+,w- and 12..14 are the three P tests.
using Row=array<int,15>;
vector<Row> states() {
    vector<Row> v;
    for(int a=0;a<3;++a) for(int b=3;b<6;++b) {
        Row r{};
        r[a]=r[b]=r[12]=r[13]=r[14]=1;
        v.push_back(r);
    }
    for(int word=0;word<27;++word) {
        Row r{};
        int j=word;
        for(int k=0;k<3;++k,j/=3) if(j%3) {
            r[6+k+(j%3==2?3:0)]=1;
            r[12+k]=1;
        }
        v.push_back(r);
    }
    return v;
}
const auto rows=states();
struct Node {
    std::map<int,Node> children;
    vector<std::pair<int,int>> observations;
    int legal(int back=-1) const {
        int answer=0;
        vector<std::pair<int,int>> requirements;
        for(auto& [edge,child]:children)
            requirements.emplace_back(edge,child.legal(edge<6?edge+6:edge-6));
        for(const auto& r:rows) {
            bool ok=true;
            for(auto [k,value]:observations) if (r[12+k]!=value) ok=false;
            for(auto [edge,mask]:requirements) if (!(mask & (1<<r[edge]))) ok=false;
            if (ok) answer|=(back<0?1:1<<r[back]);
        }
        return answer;
    }
};

struct Stats {
    I leaves=0, skipped=0, made=0, used=0, observations=0, inside=0;
    I planes=0, checks=0, maxDepth=0, maxPath=0;
} total;
struct Witness {
    I v;
    vector<Plane> p;
    bool used=false;
    Witness() {
        I x=read(-H,H),y=read(-H,H);
        v=read(0,H);
        I n=read(1,10000);
        ++total.made;
        total.observations+=n;
        Node root;
        for(int i=0;i<n;++i) {
            I code=read(0,(I(1)<<36)-1);
            int k=int(read(0,2)),value=int(read(0,1));
            int outside=int(value?read(-1,-1):read(0,10));
            total.inside+=value;
            vector<int> path;
            for(;code;code/=16) {
                int d=int(code%16)-1;
                ensure(0<=d&&d<12,"invalid path");
                ensure(path.empty() || abs(d-path.back())!=6,"immediate return");
                path.push_back(d);
            }
            std::reverse(path.begin(),path.end());
            total.maxPath=std::max(total.maxPath,I(path.size()));
            Node* current=&root;
            for(int d:path) current=&current->children[d];
            current->observations.emplace_back(k,value);
            auto expr=expand(frame,x,y,path,k);
            if(value) for(int j=0;j<11;++j) p.emplace_back(frame,expr,v,j,-1);
            else p.emplace_back(frame,expr,v,outside,1);
        }
        total.planes+=p.size();
        ensure(!root.legal(),"no Boolean contradiction");
    }
    void prove(const Box& b) {
        if (!used) used=true,++total.used;
        I d=std::max(abs(b.lo[3]-v),abs(b.hi[3]-v));
        ensure(d<=H/4,"reference angle too far");
        I h=up(W(PI.hi)*d,3*S);
        ensure(1000*h<263*H,"angle budget");
        for(auto& e:p) ensure(e.proves(b,h),"plane not strict");
        total.checks+=p.size();
    }
};

struct Check {
    vector<Witness> certs;
    void visit(Box b,I depth=0) {
        total.maxDepth=std::max(total.maxDepth,depth);
        char t;
        while ((t=tag())=='C') certs.emplace_back();
        if (t=='!') {
            ensure(3*b.lo[0]>2*H || 3*b.hi[0]<-2*H,"centroid");
            ++total.skipped;
            ++total.leaves;
        } else if (t==':') {
            I i=read(0,I(certs.size())-1);
            certs[i].prove(b);
            ++total.leaves;
        } else {
            int j=t=='c'?0:t=='x'?1:t=='y'?2:t=='v'?3:-1;
            ensure(j!=-1,"unknown instruction");
            I width=b.hi[j]-b.lo[j];
            ensure(width>=2 && width%2==0,"invalid split");
            Box left=b;
            left.hi[j]=b.lo[j]+=width/2;
            visit(left,depth+1);
            visit(b,depth+1);
        }
    }
};
void run() {
    for(I k=0;k<16;++k) {
        ensure(tag()=='B'&&read(0,15)==k,"wrong band");
        auto before=total;
        Check{}.visit({{-H,-3*H,-2*H,k*(H/16)},{H,3*H,2*H,(k+1)*(H/16)}});
        cout<<"band "<<k<<" leaves "<<total.leaves-before.leaves
            <<" centroid "<<total.skipped-before.skipped
            <<" lists "<<total.made-before.made<<" used "<<total.used-before.used<<"\n";
    }
    cin>>std::ws;
    ensure(cin.eof()&&!cin.bad(),"trailing input");
    cout<<"bands 16 leaves "<<total.leaves<<" centroid "<<total.skipped
        <<" by list "<<total.leaves-total.skipped<<" depth "<<total.maxDepth<<"\n"
        <<"lists "<<total.made<<" used "<<total.used<<" observations "<<total.observations
        <<" inside "<<total.inside<<" outside "<<total.observations-total.inside
        <<" path length <= "<<total.maxPath<<"\n"
        <<"planes "<<total.planes<<" strict tests "<<total.checks<<"\n";
}
}
int main() {
    std::ios::sync_with_stdio(false);
    cin.tie(nullptr);
    try {run();}
    catch(const std::exception& e) {
        std::cerr<<"Rejected after "<<total.leaves<<" leaves and "<<total.made
                 <<" lists: "<<e.what()<<"\n";
        return 1;
    }
}
