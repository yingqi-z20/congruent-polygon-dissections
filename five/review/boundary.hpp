// Included ONLY in a temporary, instrumented copy of the positive-center scan.
// Independent verification of the reasons for returning a disjunction at a
// sample point. The original search does not see the checker's answers.
#pragma once
namespace Boundary {
using Bits=__uint128_t;
static void require(bool p,const char* tag){
    if(!p) throw logic_error(string("boundary check: ")+tag);
}
struct Totals {
    I grids=0, keys=0, probes=0, rejected=0, decisions=0, empty=0;
    I axis=0, triple=0, mandatory=0, nodes=0, forbidden=0, angular=0;
    I supports=0, turns=0, mirrors=0, loose=0, tight=0, always=0, listed=0;
    ~Totals(){
        cerr<<"Boundary "<<grids<<" "<<keys<<" "<<probes<<" "<<rejected<<" "
            <<decisions<<" "<<empty<<" "<<axis<<" "<<triple<<" "<<mandatory<<" "
            <<nodes<<" "<<forbidden<<" "<<angular<<" "<<supports<<" "<<turns<<" "
            <<mirrors<<" "<<loose<<" "<<tight<<" "<<always<<" "<<listed<<"\n";
    }
};
static Totals count;
static I floorQ(I x,I y){return x>=0?x/y:-((-x+y-1)/y);}
static I rem(I x){return x-N*floorQ(x,N);}
static bool same(Cut a,Cut b){
    return a.v==b.v&&a.x==b.x&&a.y==b.y&&a.z==b.z;
}
static bool has(const vector<Cut>& terms,Cut a){
    for(Cut b:terms)if(same(a,b))return true;
    return false;
}
struct Span{
    I a,b;
    Span add(Span w)const{return {a+w.a,b+w.b};}
    Span plus(I z)const{return {a+z,b+z};}
    Span neg()const{return {-b,-a};}
    // Endpoints touching a half-step are impossible by nonresonance.
    bool locked(I radius)const{
        I period=N*floorQ(a+radius,N);
        return a>=period-radius&&b<=period+radius;
    }
    // Here the only possible equality at a box boundary is a constant
    // affine angle. Constant labels are tested with strict gap endpoints.
    bool gap(I front,I back)const{
        if(a==b){
            I x=rem(a);
            return x!=0&&(x<front||x>N-back);
        }
        I l=N*floorQ(a,N);
        return b<=l+front || (a>=l+N-back&&b<=l+N);
    }
};
struct Grid{
    array<Bits,200> hits;
    array<array<int,3>,128> incident;
    array<array<int,3>,200> rows;
    array<Span,200> span;
    void build(const Region& v,const Search& h,int radius){
        ++count.grids;
        require(radius==3||radius==4,"radius");
        require(h.mid<=128&&h.cn<=200&&h.n<=400,"capacity");
        require(h.g.xy==h.xy&&h.g.range.size()==h.xy.size(),"range order");
        int a=h.fold.a,b=h.fold.b,m=h.fold.h;
        auto id=[&](int x,int y){
            int result=-1;
            for(int i=0;i<h.n/2;++i){
                int l=x-h.xy[i].first, r=y-h.xy[i].second;
                bool eq=m?((I(a)*l+I(b)*r)%m==0):
                        a?(l%a==0&&l/a*b==r):
                        b?(!l&&r%b==0):(!l&&!r);
                if(!eq)continue;
                require(result<0,"duplicate label");
                result=i;
            }
            require(result>=0,"label");
            return result;
        };
        auto dist=[](int x,int y){return (abs(x)+abs(y)+abs(x+y))/2;};
        int lim=radius+2;
        for(int x=-lim;x<=lim;++x)for(int y=-lim;y<=lim;++y){
            if(dist(x,y)>lim)continue;
            auto [l,r]=h.xy[id(x,y)];
            require(dist(l,r)<=dist(x,y),"representative");
            I q=0;bool first=true;
            for(auto p:v.v){
                Z d=Z(x-l)*p.x-Z(y-r)*p.y;
                require(d%(11*p.h)==0,"invalid fold");
                if(first){q=I(d/(11*p.h));first=false;}
                require(d==Z(11)*q*p.h,"nonconstant fold");
            }
        }
        for(int i=0;i<h.n/2;++i){
            auto [l,r]=h.xy[i];
            require(id(l,r)==i&&dist(l,r)<=lim,"point index");
            require((2*i<h.mid)==(dist(l,r)<=radius),"inner ball");
            require((2*i<h.cn)==(dist(l,r)<lim),"column ball");
            span[i]={h.g.range[i].l,h.g.range[i].r};
            require(span[i].a<=span[i].b,"inverted interval");
            bool low=false,high=false;
            for(auto p:v.v){
                Z d=F*(Z(l)*p.x-Z(r)*p.y);
                require(Z(span[i].a)*p.h<=d&&d<=Z(span[i].b)*p.h,"angle lost");
                low|=d<Z(span[i].a+1)*p.h;
                high|=d>Z(span[i].b-1)*p.h;
            }
            // A constant angle on a tested grid endpoint must have
            // a singleton interval, or an open-side test would be unsafe.
            require(low&&high,"angle not outward rounded to nearest grid");
        }
        for(int u=0;u<h.cn;++u){
            auto [x,y]=h.xy[u/2];int neg=u%2,t=neg?-1:1;
            hits[u]=0;
            rows[u]={u^1,2*id(x+t,y)+neg,2*id(x,y+t)+neg};
            auto r=rows[u];
            require(r[0]!=r[1]&&r[1]!=r[2]&&r[0]!=r[2],"repeated row");
            for(int k:rows[u])if(k<h.mid)hits[u]|=Bits(1)<<k;
            if(u<h.mid)incident[u]={u^1,2*id(x-t,y)+neg,2*id(x,y-t)+neg};
        }
        require(h.xy[0]==make_pair(0,0)&&co(N/4)==0,"origin");
    }
};
static Grid grid;
struct Reason{Test test;Cut sent;};
static vector<Reason> record;
static vector<Cut> needed;
static void rejected(Test z,Cut sent){record.push_back({z,sent});}
static void reset(){record.clear();}
static Z value(Cut t,const Point& p){
    return Z(t.x)*p.x+Z(t.y)*p.y+Z(t.z)*p.z-Z(t.v)*p.h;
}
// For a first-order bound the error majorant is convex in the displacement.
// Compare directly at every vertex. No use of Test::relax or Poly::range.
static void check_cut(const Search& h,const Reason& claim){
    Test z=claim.test;
    Cut f=claim.sent;
    bool simple=same(f,{z.p.x,z.p.y,z.p.z,z.p.v+2*z.h+64});
    if(simple)++count.loose;else ++count.tight;
    bool all=true;
    require(!h.dom->V.empty(),"empty domain");
    for(auto& p:h.dom->V){
        Z t=value(f,p);
        all=all&&t>0;
        if(!simple){
            Z d=value(z.d,p);
            Z b=(d<0?-d:d)+Z(z.h)*p.h;
            Z upper=(b/U)*z.h+((b%U)*z.h+U-1)/U;
            require(value(z.p,p)-t>=upper+48*p.h,"insufficient plane slack");
        }
    }
    if(all)++count.always;
    else{
        require(has(h.why->v,f),"missing individual alternative");
        if(!has(needed,f))needed.push_back(f);
        ++count.listed;
    }
}

// Reconstruct the projections directly from the two rows of formula (2).
// The derivative in the moving normal is its +quarter-turn evaluation.
struct PointCheck{
    const Search& h;
    const bool X;
    I base,f;
    Span t;
    Bits proved[2]={};
    explicit PointCheck(const Search& s):h(s),X(s.src.X),base(s.src.base),f(s.src.rem),t{s.t.l,s.t.r}{}
    Cut moving(I w,int e,int sign)const{
        I nx=co(w),ny=e*co(N/4-w);
        I k=((DEN-f)*co(e*w-base)+f*co(e*w-base-F))/DEN;
        return {X?0:-sign*nx,X?-sign*nx:0,X?-sign*ny:0,-sign*k};
    }
    bool match(Cut p,Cut d,I rad)const{
        I err=(rad*(4*U)+(7*F-1))/(7*F);
        if(err>U)return false;
        for(const auto& q:record)if(q.test.h==err&&same(p,q.test.p)&&same(d,q.test.d)){
            check_cut(h,q);return true;
        }
        return false;
    }
    bool plane(Span phase,int e,bool destX)const{
        if(record.empty())return false;
        I theta=(phase.a+phase.b)/2;
        I rad=max(theta-phase.a,phase.b-theta);
        if(rad*4>7*F)return false;
        for(int j=0;j<11;++j){
            // Vertices in the rotated chart are half-integral for odd d.
            I w=j*F+(destX&&(h.d&1)?0:F/2);
            I z=w-theta;
            Cut p=moving(z,e,1);
            if(destX){p.y+=co(w);p.z+=co(N/4-w);}
            else p.x+=co(w);
            p.v+=co(F/2);
            if(match(p,moving(z+N/4,e,1),rad))return true;
        }
        return false;
    }
    bool divided(Span phase,bool mirror)const{
        if(record.empty())return false;
        for(I w:{base+F/2,base-F/2}){
            if(f&&w<base)continue;
            Span a=phase.plus(mirror?2*w:0);
            I q=floorQ(a.a,N);
            if(a.b>(q+1)*N)continue;
            // A constant turn of zero cannot be divided out. In the X
            // mirror case phase=s+2t cannot be resonant on any true input.
            if(a.a==a.b&&!rem(a.a)&&!(mirror&&X))continue;
            int sign=1;
            I shift=2*w-N/2+q*N;
            if(mirror){
                sign=q%2?1:-1;
                shift=N/2;
            }
            I left=shift-phase.b,right=shift-phase.a;
            I z=(left+right)/4;
            I radius=(max(right-2*z,2*z-left)+1)/2;
            if(match(moving(z,1,sign),moving(z+N/4,1,sign),radius))return true;
        }
        return false;
    }
    bool pure(int u)const{
        if(!h.vertex)return false;
        Span s=grid.span[u/2];
        if(X){
            if(u&1)return h.full&&t.add(t).add(s).plus(2*base).locked(F);
            if(abs(base)*2==h.d*F&&h.G<=N/2){
                I band=2*h.d*F-N/2;
                return s.gap(base<0?band:0,base>0?band:0);
            }
            return false;
        }
        bool direct=false;
        for(int j:grid.rows[u]){
            direct|=j<2;
            if(grid.span[j/2].gap((2*h.m+1)*F,h.m?0:F))return true;
        }
        if(h.m||h.d!=4||h.G>4*F)return false;
        Span diff=(u%2?s.neg():s).add(t.neg());
        return diff.locked(2*F)||(direct&&diff.plus(h.flip?2*F:-2*F).locked(F));
    }
    void justify(int u){
        require(0<=u&&u<h.cn,"column");
        Bits b=Bits(1)<<(u%128);
        if(proved[u/128]&b)return;
        proved[u/128]|=b;
        ++count.forbidden;
        if(pure(u)){++count.angular;return;}
        int e=(u&1)?-1:1;
        Span s=grid.span[u/2];
        if(X){
            if(e>0&&divided(s,false)){++count.turns;return;}
            if(e<0&&divided(s.add(t).add(t),true)){++count.mirrors;return;}
        }else for(int j:grid.rows[u]){
            Span q=grid.span[j/2];
            if(divided(q,false)){++count.turns;return;}
            if(divided(q,true)){++count.mirrors;return;}
        }
        Span eta=X?t:Span{0,0};
        for(int j:grid.rows[u]){
            if(plane(grid.span[j/2].add(eta),1,false)){++count.supports;return;}
        }
        // e(s+eta)-t. Combine coefficients before enclosing t in an
        // interval. For X -> X with positive sign the two terms cancel.
        Span a=e>0?s:s.neg();
        for(int c=1-(X?e:0);c>0;--c)a=a.add(t.neg());
        if(plane(a,e,true)){++count.supports;return;}
        cerr<<"u "<<u<<" X "<<X<<" vertex "<<h.vertex<<" m "<<h.m<<" d "<<h.d<<" G "<<h.G<<" base "<<base<<" rem "<<f<<" span "<<s.a<<","<<s.b<<" t "<<t.a<<","<<t.b<<" rows ";
        for(int i:grid.rows[u])cerr<<i<<":"<<grid.span[i/2].a<<","<<grid.span[i/2].b<<" ";
        cerr<<"rejects "<<record.size()<<"\n";
        for(auto z:record)cerr<<z.test.p.x<<","<<z.test.p.y<<","<<z.test.p.z<<","<<z.test.p.v<<"  "<<z.test.d.x<<","<<z.test.d.y<<","<<z.test.d.z<<","<<z.test.d.v<<"  "<<z.test.h<<"\n";
        throw logic_error("boundary check: unsupported forbidden column");
    }
    bool allowed(int u){
        if(h.seen[u]!=h.serial||h.memo[u])return true;
        justify(u);
        return false;
    }
    // Start with the two root rows. Select the first unmatched row. No
    // blocked-row propagation, depth limit, heuristic or search budget.
    bool possible(Bits mask){
        ++count.nodes;
        constexpr Bits even=(~Bits(0))/3;
        Bits req=(((mask&even)<<1)|((mask>>1)&even)|3)&~mask;
        if(!req)return true;
        auto lo=uint64_t(req);
        int j=lo?__builtin_ctzll(lo):64+__builtin_ctzll(uint64_t(req>>64));
        require(j<h.mid,"outside row");
        for(int u:grid.incident[j]){
            if(grid.hits[u]&mask)continue;
            if(allowed(u)&&possible(mask|grid.hits[u]))return true;
        }
        return false;
    }
    void verify(){
        if(X&&!allowed(0))return;
        require(!possible(X?grid.hits[0]:0),"assignment survives");
    }
};

struct Request{
    int index;
    bool X,vertex,full;
    int m;
};
static Request expected[3];
static int used,want;
static bool success;
static I ell;
static int side;
static void start(const Cover& x,int key){
    ++count.keys;
    used=0;success=false;needed.clear();
    const auto& c=x.C;
    side=x.side;
    require((side==0||side==1)&&c.d==x.h.d&&c.d==4-c.m&&(c.m==0||c.m==1),"case");
    require(int(c.A.size())==1+c.m&&int(c.B.size())==1+c.d,"chain lengths");
    for(int j=0;j<=c.m;++j)require(c.A[j]==j,"Y chain");
    for(int j=0;j<=c.d;++j)require(c.B[j]==2*j-c.d,"X chain");
    ell=(6+c.m)*F/2;
    if(side)ell=N-ell;
    require(ell==x.ell&&x.h.flip==side,"chain midpoint");
    if(key>=0){
        require(key>0&&2*key<=11*DEN&&key%DEN,"edge index");
        want=2*key==11*DEN?2:3;
        expected[0]={key,false,false,false,0};
        expected[1]={key,true,false,false,0};
        expected[2]={-key,true,false,false,0};
    }else{
        want=1;
        int j=-key-1;
        if(j<int(c.A.size())){
            int k=c.A[j];
            require(0<=k&&k<=c.m,"Y vertex");
            expected[0]={-k*DEN,false,true,false,k};
        }else{
            int k=c.B.at(j-c.A.size());
            I a=ell+I(k)*F/2;
            require(a%F==0&&a>=F&&a<=10*F,"X vertex");
            int absolute=int(min(a,N-a)/F);
            require(absolute>=c.m+1&&absolute<=5&&((a>N/2)==bool(side)),"vertex chain");
            // The public test uses the smaller of the two reflected
            // absolute indices. It may refrain from using a full corner.
            bool complete=x.h.G<=N/2&&x.h.G<=I(6+c.m-abs(k))*F;
            require(!complete||x.h.G<=2*absolute*F,"corner");
            expected[0]={int(a/F)*DEN,true,true,complete,0};
        }
    }
}
static bool point(const Search& h,bool ok){
    require(!success&&used<want,"unexpected source");
    auto r=expected[used++];
    I k=floorQ(r.index,DEN);
    require(r.index==h.src.k&&h.src.X==r.X&&h.src.base==k*F-(r.X?ell:0)&&
            h.src.rem==r.index-k*DEN&&h.vertex==r.vertex&&h.full==r.full&&r.m==h.m,
            "source parameters");
    ++count.probes;
    if(!ok){
        ++count.rejected;
        PointCheck check(h);check.verify();
    }
    success=ok;
    return ok;
}
static bool finish(const Why& e,bool ok){
    require(ok==!success&&(!ok||used==want),"sources incomplete");
    if(ok){
        ++count.decisions;
        if(e.v.empty())++count.empty;
        if(want==1)++count.mandatory;
        else if(want==2)++count.axis;
        else ++count.triple;
        for(auto c:needed)require(has(e.v,c),"source alternative lost");
    }
    return ok;
}
} // namespace Boundary
