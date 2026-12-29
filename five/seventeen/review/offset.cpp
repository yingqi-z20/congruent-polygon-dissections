// Adapted from five/thirteen/review/offset.cpp. The band width depends on beta.
// A second verifier for the n=17 sixfold branch. Independent of five/offset/.
// The input is a sequence of complete binary subdivisions, not samples.
#include "../../review/trig.hpp"
#include <string>

namespace {
constexpr I M=I(1)<<22;
struct Cell {
    array<I,5> mid,r;
};
// One Laurent monomial in v times a coordinate or a fixed integer times 1/M.
// The phase unit is pi/102. Variables in order are c, x, y, e.
struct Term {int var,k,power; I mult;};
struct Form {
    vector<Term> terms;
    Form operator+(const Form& a)const {
        Form z=*this;
        z.terms.insert(z.terms.end(),a.terms.begin(),a.terms.end());
        return z;
    }
    Form operator*(I d)const {
        Form z=*this;
        for(auto& t:z.terms) t.mult*=d;
        return z;
    }
    Form operator-(const Form& a)const {return *this+a*(-1);}
    Form rot(int j,int power=0)const {
        Form z=*this;
        for(auto& t:z.terms) t.k+=j,t.power+=power;
        return z;
    }
    Form bar()const {
        Form z=*this;
        for(auto& t:z.terms) t.k=-t.k,t.power=-t.power;
        return z;
    }
};
const Form c{{{1,0,0,1}}},b{{{2,0,0,1},{3,51,0,1}}},e{{{4,0,0,1}}};
Form unit(int phase,I length=M) {return {{{0,phase,0,length}}};}
Form edge(int k,I a,I length=M) {return unit(12*k,length-a)+unit(12*(k+1),a);}

struct Affine {
    I mid;
    array<I,5> slope;
    bool done()const {
        I low=mid;
        for(I t:slope) low-=abs(t);
        return low>0;
    }
    // Solve r*f+g>0, r>0 by intersecting the 32 open bounds on r.
    bool disjoint(const Affine& g)const {
        I ln=0,ld=1,rn=1,rd=0;
        for(int word=0;word<32;word++) {
            I x=mid,y=g.mid;
            for(int j=0;j<5;j++) {
                if(word&(1<<j)) x+=slope[j],y+=g.slope[j];
                else x-=slope[j],y-=g.slope[j];
            }
            if (x<=0 && y<=0) return false;
            if (x>0 && y<=0 && W(-y)*ld>W(ln)*x) ln=-y,ld=x;
            if (x<0 && W(y)*rd<W(rn)*(-x)) rn=y,rd=-x;
        }
        return W(ln)*rd<W(rn)*ld;
    }
};
struct Table {
    I angle;
    array<array<I,204>,19> values{};
    explicit Table(I a):angle(a) {
        for(auto& row:values) row.fill(U+1);
    }
    I at(int k,int j) {
        ensure(abs(j)<=9,"angular degree");
        I& ref=values[9+j][(k%204+204)%204];
        if (ref!=U+1) return ref;
        // M=H/2. Direct, outward Taylor evaluation with rational pi bounds.
        auto z=cos_interval(k*H+204*j*angle,102);
        constexpr I Q=S/U;
        I a=(z.lo+z.hi);
        I r=std::clamp((a+(a<0?-Q:Q))/(2*Q),-U,U);
        ensure(r*Q-3*Q/4<z.lo && z.hi<r*Q+3*Q/4,"trig enclosure");
        return ref=r;
    }
};
struct Cut {
    array<I,5> f{},g{};
    I rem=0;
    // The requested assertion is Re(form)>0, including the apothem if needed.
    Cut(Table& tab,const Form& form) {
        I weight=0;
        ensure(form.terms.size()<=40,"too many terms");
        for(auto z:form.terms) {
            I size=abs(z.mult)*(z.var ? 3*M : 1);
            weight+=size;
            ensure(weight<=110*M && abs(z.power)<=9,"coefficient budget");
            rem+=size*z.power*z.power;
            f[z.var]+=z.mult*tab.at(z.k,z.power);
            g[z.var]+=z.mult*z.power*tab.at(z.k+51,z.power);
        }
    }
    Affine lower(const Cell& cell,I shift,I h)const {
        Affine a{f[0]-512*M,{}};
        I gd=g[0],r=0;
        for(int j=0;j<4;j++) {
            a.mid+=f[j+1]*cell.mid[j];
            a.slope[j]=f[j+1]*cell.r[j];
            gd+=g[j+1]*cell.mid[j];
            r+=abs(g[j+1])*cell.r[j];
        }
        // One affine minorant for both the single- and dual-list tests.
        I tangent=I(W(gd)*PI.lo/(M*S_W));
        a.slope[4]=tangent*cell.r[4];
        a.mid+=tangent*shift-up(W(r)*h,M)-up(W(rem)*U*h*h,2*M*M);
        return a;
    }
    static constexpr W S_W=S;
};
// All 82 local rows, including the two w entries and the three P tests.
using Row=array<int,18>;
vector<Row> all_rows() {
    vector<Row> rows;
    for(int bits=0;bits<(1<<12);++bits) {
        int q[6],t[6];
        for(int i=0;i<6;i++) q[i]=(bits>>i)&1,t[i]=(bits>>(6+i))&1;
        int sum=q[0]+q[1]+q[2];
        if(sum>1 || sum!=q[3]+q[4]+q[5]) continue;
        for(int w=0;w<64;++w) {
            Row r{};
            bool ok=true;
            for(int i=0;i<6;i++) r[i]=q[i],r[6+i]=(w>>i)&1;
            for(int j=0;j<3;j++) {
                r[12+j]=q[j]+2*q[j+3]+4*t[j]+8*t[j+3];
                int l=sum-q[j]+t[j];
                if(l!=sum-q[j+3]+t[j+3]) ok=false;
                r[15+j]=l+r[6+j]+r[9+j];
                if(r[15+j]>1) ok=false;
            }
            if(ok) rows.push_back(r);
        }
    }
    ensure(rows.size()==82,"local equations");
    return rows;
}
const auto rows=all_rows();
struct Node {
    std::map<int,Node> children;
    vector<std::pair<int,int>> obs;
    int legal(int beta,int back=-1)const {
        vector<std::pair<int,int>> req;
        for(auto [k,val]:obs) req.emplace_back(15+k,1<<val);
        for(auto& [edge,child]:children)
            req.emplace_back(edge,child.legal(beta,edge<12?(edge+6)%12:edge));
        int can=0;
        for(auto& r:rows) {
            bool ok=true;
            for(auto [index,mask]:req)
                if (!(mask & (1<<r[index]))) {ok=false;break;}
            if(!ok) continue;
            if(back<0) return 1;
            int s=r[back];
            if(back>=12) {
                // Return the q,t quadruple in the *parent's* order.
                int a=s&1,b=(s>>1)&1,c=(s>>2)&1,d=s>>3;
                s=beta ? d+2*c+4*b+8*a : c+2*d+4*a+8*b;
            }
            can|=1<<s;
        }
        return can;
    }
};

struct Stats {
    I leaves=0,shape=0,single=0,refined=0,paired=0,used=0;
    I centers=0,gates=0,trees=0,treeObs=0,gatePairs=0,envelopes=0;
    I planes=0,tests=0,ratios=0,depth=0,path=0;
    void print(int beta,int k) const {
        cout<<beta<<' '<<k<<' '<<leaves<<' '<<shape<<' '<<single<<' '
            <<refined<<' '<<paired<<' '<<used<<' '<<centers<<' '<<gates<<' '
            <<trees<<' '<<treeObs<<' '<<gatePairs<<' '<<envelopes<<' '<<planes
            <<' '<<tests<<' '<<ratios<<' '<<depth<<' '<<path<<'\n';
    }
};
struct Witness {
    I v;
    int beta;
    vector<Cut> lines;
    bool used=false;
    void polygon(Table& t,Form p,int side,bool inside=false) {
        ensure(0<=side&&side<17,"invalid polygon side");
        Form dist=p.rot(-12*side-6)-unit(6);
        lines.emplace_back(t,inside?dist*(-1):dist);
    }
    void center(Table& t,Stats& s) {
        ++s.centers;
        I sign=read(-1,1);
        ensure(sign!=0 && beta==0,"centroid sign or orientation");
        Form test=(c*6+e*2+b.rot(0,1)*4)*sign+(unit(0).rot(0,1)-unit(0))*5;
        lines.emplace_back(t,test);
    }

    Form T(const Form& z)const {return (beta?z.bar():z)*(-1)-e;}
    void fail(Table& t,const Form& z,int q) {
        ensure(q>=0&&q<68,"K index");
        Form image;
        switch(q/17) {
            case 0:image=c+z.rot(34);break;
            case 1:image=c+z.rot(-34);break;
            case 2:image=c+e+z;break;
            case 3:image=(b-z).rot(0,1);break;
        }
        polygon(t,image,q%17);
    }
    struct Notes {
        vector<int> a;
        size_t i=0;
        int pop() {
            ensure(i<a.size(),"incomplete gate");
            return a[i++];
        }
    };
    // If a child uses a further PAIRS record it is T(child) that is paired.
    void exclude(Table& t,Stats& s,Notes& proof,const Form& z,int depth) {
        ensure(depth<=10,"pairing depth");
        int q=proof.pop();
        constexpr int UD=100000,REV=100001,PAIRS=100002;
        if(q==UD) {
            ++s.envelopes;
            for(int j:{34,-34}) {
                int code=proof.pop();
                ensure(code<18*17,"envelope index");
                int theta=code/51,r=code/17%3;
                polygon(t,c+(z+e.rot(j)).rot(34*theta)-e.rot(68*r),code%17);
            }
        } else if (q==PAIRS || q==REV) {
            ++s.gatePairs;
            if(q==REV) ensure(!depth&&proof.pop()==PAIRS,"misplaced T");
            auto w=(depth||q==REV)?T(z):z;
            for(int j:{68,136}) exclude(t,s,proof,w.bar().rot(j),depth+1);
        } else {
            ensure(q<136,"K condition");
            fail(t,q<68?z:T(z),q%68);
        }
    }
    void gate(Table& t,Stats& s) {
        ++s.gates;
        int k=int(read(0,16));
        Form p=edge(k,read(0,M));
        I n=read(10,50000);
        Notes proof{};
        for(I j=0;j<n;j++) proof.a.push_back(int(read(0,100002)));
        Form x1=b-p.rot(0,-1),x2=b-p.bar().rot(0,-1);
        // Five potential inverse images in A, then five in Z.
        for(auto& z:{x1,x2,(p-c).rot(-34),(p-c).rot(34),p-c-e}) {
            int code=proof.pop();
            ensure(code<136,"A condition");
            fail(t,code<68?z:z.bar(),code%68);
        }
        for(auto& z:{x1,x2,c-p,(c-p).rot(68),(c-p).rot(136)})
            exclude(t,s,proof,z,0);
        ensure(proof.i==proof.a.size(),"extra gate notes");
    }
    Form advance(const Form& z,int edge)const {
        int r=-68*(edge%3);
        Form d=b.rot(0,1)-c;
        switch(edge/3) {
            case 0:return z.rot(0,1)+d.rot(r);
            case 1:return z.rot(0,-1)+d.bar().rot(r);
            case 2:return (z-d.rot(r)).rot(0,-1);
            case 3:return (z-d.bar().rot(r)).rot(0,1);
            default:return e.rot(r)-z;
        }
    }
    void tree(Table& t,Stats& s) {
        ++s.trees;
        int k=int(read(-1,16));
        I x=read(-3*M,3*M),y=read(-3*M,3*M);
        if(k!=-1) ensure(0<=x&&x<=y&&y<M,"seed position");
        Form p=k<0?unit(0,x)+unit(51,y):edge(k,x,y);
        Node root;
        I n=read(1,100000);
        s.treeObs+=n;
        for(I i=0;i<n;i++) {
            I code=read(0,(I(1)<<36)-1);
            int pos=int(read(0,2)),inside=int(read(0,1));
            int side=int(inside?read(-1,-1):read(0,16));
            vector<int> path;
            for(;code;code/=16) {
                int j=int(code%16)-1;
                ensure(j>=0,"invalid path");
                if(!path.empty()) ensure(path.back()!=(j<12?(j+6)%12:j),"immediate return");
                path.push_back(j);
            }
            s.path=std::max(s.path,I(path.size()));
            Form z=p-c;
            Node* a=&root;
            for(auto it=path.rbegin();it!=path.rend();++it) {
                z=advance(z,*it);
                a=&a->children[*it];
            }
            a->obs.emplace_back(pos,inside);
            Form w=c+z.rot(68*pos);
            if (inside) for(int j=0;j<17;j++) polygon(t,w,j,true);
            else polygon(t,w,side);
        }
        ensure(!root.legal(beta),"tree has a legal assignment");
    }
    Witness(char kind,int orientation,Stats& s):v(read(0,M)),beta(orientation) {
        Table t(v);
        if (kind=='R') center(t,s);
        else if(kind=='G') gate(t,s);
        else tree(t,s);
        s.planes+=lines.size();
    }
    void evaluate(const Cell& b,Stats& s,vector<Affine>* residual=nullptr) {
        if(!used) ++s.used,used=true;
        I shift=b.mid[4]-v,wide=abs(shift)+b.r[4];
        ensure(wide<=(residual?M/16:M/8),"angle radius");
        I h=up(W(PI.hi)*wide,S);
        ensure(h*5<2*M,"angle error");
        for(auto& line:lines) {
            auto a=line.lower(b,shift,h);
            if(!a.done()) {
                ensure(residual!=nullptr,"non-strict plane");
                residual->push_back(a);
            }
        }
        s.tests+=lines.size();
    }
};

struct Check {
    int beta;
    Stats s{};
    vector<Witness> certs{};
    Witness& get() {
        I k=read(0,I(certs.size())-1);
        return certs[k];
    }
    void visit(Cell b,I depth=0) {
        s.depth=std::max(depth,s.depth);
        char t;
        while((t=tag())=='R' || t=='G' || t=='T') certs.emplace_back(t,beta,s);
        if(t=='!') {
            I x=std::max(I(0),abs(b.mid[0])-b.r[0]),y=std::max(I(0),abs(b.mid[3])-b.r[3]);
            ensure(4*(x+y)>5*M,"shape bound");
            ++s.shape;
        } else if (t==':') {
            get().evaluate(b,s);
            ++s.single;
        } else if (t=='~') {
            vector<Affine> r;
            get().evaluate(b,s,&r);
            ensure(r.empty(),"invalid refinement");
            ++s.refined;
        } else if (t=='=') {
            vector<Affine> x,y;
            get().evaluate(b,s,&x);
            ensure(tag()==',',"missing second list");
            get().evaluate(b,s,&y);
            for(auto& a:x) for(auto& d:y) {
                ensure(a.disjoint(d),"jointly nonpositive pair");
                ++s.ratios;
            }
            ++s.paired;
        } else {
            auto j=std::string("cxyet").find(t);
            ensure(j<5,"invalid instruction");
            ensure(b.r[j]>0 && b.r[j]%2==0,"invalid split");
            b.r[j]/=2;
            b.mid[j]-=b.r[j];
            visit(b,depth+1);
            b.mid[j]+=2*b.r[j];
            visit(b,depth+1);
            return;
        }
        ++s.leaves;
    }
};
void run() {
    ensure(S<=W(PI.lo) && PI.hi<4*S && PI.hi-PI.lo<1024,"pi bound");
    ensure(tag()=='B',"band");
    int beta=int(read(0,1)),k=int(read(0,(64<<beta)-1));
    Check check{beta};
    check.visit({{0,0,0,0,(2*k+1)*(M/(128<<beta))},{5*M/4,9*M/4,9*M/4,5*M/4,M/(128<<beta)}});
    check.s.print(beta,k);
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
