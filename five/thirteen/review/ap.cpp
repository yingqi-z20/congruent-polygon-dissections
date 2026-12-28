// Independent 13-gon checker for a single AP band.
#include "fourbox.hpp"
#include <limits>
#include <numeric>

namespace {
// One site has five two-bit masks: P+, P-, w+, w-, P polygon membership.
// For the asymmetric test a feasible assignment must also have P+ != P- at
// some site. At sites with no w restrictions choosing both w=0 is allowed.
struct Masks {
    array<int,36> a;
    Masks(){a.fill(1023);}
    void limit(int i,int which,int choices) {
        a[i]&=~((3^choices)<<(2*which));
    }
};
struct Transitions {
    int orientation;
    struct Pair { int src,dst; };
    array<vector<Pair>,1024> tab;
    explicit Transitions(int beta):orientation(beta) {
        for (int t=0;t<1024;t++) {
            auto ok=[t](int j,int v){return (t>>(2*j+v))&1;};
            for(int x=0;x<4;x++) for(int y=0;y<4;y++) for(int z=0;z<4;z++) {
                // x,y,z are P pairs of successive sites, P+ in bit 0.
                int r=(x&1)+((y>>beta)&1)+(z&1);
                int s=(x>>1)+((y>>(1-beta))&1)+(z>>1);
                if (r>1 || r!=s || !ok(0,y&1) || !ok(1,y>>1)) continue;
                bool possible=false;
                for (int a=0;a<=1;a++) for(int b=0;b<=1;b++)
                    if (r+a+b<=1 && ok(2,a) && ok(3,b) && ok(4,r+a+b))
                        possible=true;
                if (possible) tab[t].push_back({4*x+y,4*y+z});
            }
        }
    }
    template<bool asymmetric=false> bool feasible(const Masks& m,int h) const {
        // Each bit tracks the state where the walk started. For the asymmetric
        // query the high half records paths already encountering unequal bits.
        using Bits=std::uint32_t;
        array<Bits,16> current{};
        for (int j=0;j<16;j++) current[j]=Bits(1)<<j;
        for (int k=0;k<h;k++) {
            array<Bits,16> next{};
            Bits any=0;
            for (auto [a,b]:tab[m.a[k]]) {
                Bits x=current[a];
                if constexpr (asymmetric)
                    if ((a%4)==1 || (a%4)==2) x=(x<<16)|(x&0xffff0000u);
                next[b]|=x;
                any|=x;
            }
            if (!any) return false;
            current=next;
        }
        for (int j=0;j<16;j++)
            if (current[j]&(Bits(1)<<(j+(asymmetric?16:0)))) return true;
        return false;
    }
};
struct Node {
    std::map<int,Node> children;
    vector<std::pair<int,int>> observations;
    int legal(const Transitions& graph,int h,int back=-1) const {
        Masks data;
        for(auto [k,v]:observations) data.limit(k,4,1<<v);
        for(auto& [edge,child]:children) {
            int can=child.legal(graph,h,(edge+2*h)%(4*h));
            if(!can) return 0;
            data.limit(edge%h,edge/h,can);
        }
        if (back<0) return graph.feasible(data,h);
        int result=0;
        for(int bit:{1,2}) {
            Masks temp=data;
            temp.limit(back%h,back/h,bit);
            if(graph.feasible(temp,h)) result|=bit;
        }
        return result;
    }
};

struct Stats {
    I leaves=0, byStep=0, byTree=0, byVertex=0, trees=0, vertices=0, used=0;
    I observations=0, inside=0, planes=0, checks=0, maxDepth=0, maxPath=0, corners=0, tested=0;
    void print(int band)const {
        cout<<band<<' '<<leaves<<' '<<byStep<<' '<<byTree<<' '<<byVertex<<' '
            <<trees<<' '<<vertices<<' '<<used<<' '<<observations<<' '<<inside<<' '
            <<planes<<' '<<checks<<' '<<maxDepth<<' '<<maxPath<<' '<<corners<<' '<<tested<<'\n';
    }
};
vector<int> read_path(int h) {
    // Up to eight base-256 digits with values 1 through 4h.
    std::uint64_t code=0;
    cin>>std::ws; ensure(cin.peek()>='0' && cin.peek()<='9' && bool(cin>>code),"path");
    vector<int> path;
    for(;code;code/=256) {
        int d=int(code%256)-1;
        ensure(0<=d&&d<4*h,"invalid path");
        ensure(path.empty() || abs(d-path.back())!=2*h,"immediate return");
        path.push_back(d);
    }
    std::reverse(path.begin(),path.end());
    return path;
}
struct Witness {
    I v;
    vector<Plane> p;
    bool used=false,vertex;
    void ordinary(Frame f,const Transitions& g,Stats& s) {
        ++s.trees;
        I x=read(-H,H),y=read(-H,H);
        I n=read(1,100000);
        s.observations+=n;
        Node root;
        for(int i=0;i<n;i++) {
            auto path=read_path(f.h);
            int k=int(read(0,f.h-1)),value=int(read(0,1));
            int outside=int(value?read(-1,-1):read(0,12));
            s.inside+=value;
            s.maxPath=std::max(s.maxPath,I(path.size()));
            Node* current=&root;
            for(int d:path) current=&current->children[d];
            current->observations.emplace_back(k,value);
            auto expr=expand(f,x,y,path,k);
            if(value) for(int j=0;j<13;j++) p.emplace_back(f,expr,v,j,-1);
            else p.emplace_back(f,expr,v,outside,1);
        }
        ensure(!root.legal(g,f.h),"tree has an assignment");
    }
    void contact(Frame f,const Transitions& g,Stats& s) {
        ++s.vertices;
        // For h>13 the angle of the regular h-gon precludes Y contact.
        for(int t=int(f.h>13);t<=1;t++) for(int j=0;j<(t?13:7);j++) {
            ensure(read(0,1)==t&&read(0,12)==j,"missing vertex");
            Masks m;
            if (t) m.limit(0,0,2); // contact X, P_0^+=1
            int n=int(read(1,2*f.h+1));
            s.observations+=n;
            for(int i=0;i<n;i++) {
                auto path=read_path(f.h);
                int k=int(read(0,f.h-1)),ell=int(read(0,12));
                s.maxPath=std::max(s.maxPath,I(path.size()));
                ensure((!t || (!path.empty() && path.front()==2*f.h)) &&
                       (int(path.size())==t || int(path.size())==t+1),"bad contact root");
                if(int(path.size())==t) {
                    // Y at this site lies strictly outside: L_k must vanish.
                    m.limit(k,4,1);
                } else {
                    // The image of the claimed P variable would be outside.
                    int e=path.back();
                    ensure(e<2*f.h && e%f.h==k,"bad contact edge");
                    m.limit(k,e/f.h,1);
                }
                p.emplace_back(f,expand(f,0,0,path,k,j),v,ell,1);
            }
            ensure(!g.feasible<true>(m,f.h),"asymmetric contact possible");
        }
    }
    Witness(Frame f,const Transitions& g,Stats& s,char t):v(read(0,H)),vertex(t=='A') {
        if (vertex) contact(f,g,s);
        else ordinary(f,g,s);
        s.planes+=p.size();
    }
    void prove(const Box& b,Stats& s) {
        if(!used) used=true,++s.used;
        I d=std::max(abs(b.lo[3]-v),abs(b.hi[3]-v));
        ensure(d<=H/4,"reference angle too far");
        I h=up(W(PI.hi)*d,S);
        ensure(1000*h<786*H,"angle budget");
        for(auto& e:p) ensure(e.proves(b,h),"plane not strict");
        s.checks+=p.size();
        ++s.leaves;
        if(vertex) ++s.byVertex;
        else ++s.byTree;
    }
};

#include "tangents.hpp"

struct Check {
    Frame f;
    const Transitions& graph;
    Stats s{};
    vector<Witness> certs{};
    void visit(Box b,I depth=0) {
        s.maxDepth=std::max(s.maxDepth,depth);
        char t;
        while ((t=tag())=='F' || t=='A') certs.emplace_back(f,graph,s,t);
        if(t=='K') {
            corner(f,graph,s,b);
        } else if (t=='!') {
            ensure(13*f.step<f.h,"step too large");
            Range a=cos_interval(H*(13*f.h-2*f.h+26*f.step),f.D);
            Range d=cos_interval(H*(13*f.h-4*f.h+26*f.step),f.D);
            ensure(a.lo>0&&d.lo>0&&W(std::max(I(0),-b.lo[0]))*d.hi<W(a.lo)*H,
                   "step bound");
            ++s.byStep;
            ++s.leaves;
        } else if (t==':') {
            I i=read(0,I(certs.size())-1);
            certs[i].prove(b,s);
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
    ensure(tag()=='G',"group");
    int h=int(read(9,36)),step=int(read(1,(h-1)/2)),beta=int(read(0,1));
    ensure(h%(beta?6:3)==0&&std::gcd(h,step)==1,"inadmissible group");
    cout<<h<<' '<<step<<' '<<beta<<'\n';
    Transitions graph(beta);
    Masks m;
    ensure(graph.feasible<true>(m,h),"no initial asymmetric patterns");
    m.limit(0,4,1);
    ensure(!graph.feasible<true>(m,h),"incomplete asymmetric orbit");
    {
        ensure(tag()=='B',"wrong band");
        I k=read(0,15);
        Check check{{h,step},graph};
        check.visit({{-H,-2*H,-H,k*(H/16)},{H,2*H,H,(k+1)*(H/16)}});
        check.s.print(int(k));
    }
    cin>>std::ws;
    ensure(cin.eof()&&!cin.bad(),"trailing input");
}
}
int main() {
    std::ios::sync_with_stdio(false);
    cin.tie(nullptr);
    try {run();}
    catch(const std::exception& e) {
        std::cerr<<"Rejected: "<<e.what()<<"\n";
        return 1;
    }
}
