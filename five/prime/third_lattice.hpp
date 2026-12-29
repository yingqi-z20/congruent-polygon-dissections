// Extra *proposal* mechanism for h3/verify.cpp. No lattice assumption enters a
// proof. A proposal is always unrolled as a tree with the actual edge numbers
// and checked again by Local::impossible and the original exact planes.
struct Triangular {
    using Mask = Space::Mask;
    using Msg = array<unsigned char,12>;
    Space space;
    Finder& f;
    C step;
    int unit, axis, sign, K0, L, size;
    array<int,12> shift{}, direction{};
    vector<array<int,12>> dest;
    vector<Mask> masks;
    vector<int> active;
    vector<vector<Msg>> layer;
    Prediction predict;
    // Approximate u by exp(i*pi*unit/3) and t by a real multiple of omega^axis.
    Triangular(Finder& finder,int u,int a):space(finder),f(finder),unit(u),axis(a) {
        space.setup();
        sign=unit?-1:1;
        step=real(f.t[0]*conj(f.w[axis]))*f.w[axis];
        must(abs(step)>.008);
        K0=int(ceil(1.17*(1+abs(f.c))/abs(step)))+5;
        L=2*K0+1;size=(unit?2:1)*L*L;
        dest.resize(size);masks.resize(size+1);layer.resize(MAXD+1);
        for(int e=0;e<12;++e){
            int d=shift[e]=(e<3||e>=9?unit:3-unit)%3;
            int k=e%3;
            direction[e]=e-k+(3+k-d)%3;
            int a0=(e<6?d:0)+(e%6>=3?axis:0);
            int r=(6+a0-k)%3;
            int w=e<6?1:-sign;
            int x=w*((r==0)-(r==2)), y=w*((r==1)-(r==2));
            for(int i=0;i<size;i++){
                int p=sign*(i%L-K0)+x, q=sign*(i/L%L-K0)+y;
                int s=unit-i/(L*L);
                dest[i][e]=(abs(p)<=K0&&abs(q)<=K0)?p+K0+L*(q+K0)+s*L*L:size;
            }
        }
        for(int& r:masks[size].req)r=1;
    }
    C pos(int i,C base)const{
        return (i>=L*L?-base:base)+step*(double(i%L-K0)+f.w[1]*double(i/L%L-K0));
    }
    Mask read(int i,int back,int dep)const{
        Mask a=masks[i];
        if(dep&&i<size)for(int e=0;e<12;e++)if(e!=back)
            a.child[e]=layer[dep-1][dest[i][e]][direction[e]];
        return a;
    }
    int extract(int i,int back,int dep,int h,C z,K id){
        Mask a=read(i,back,dep);
        int val=a.infer(back);
        for(int e=0;e<12;e++)if(a.child[e]!=3){
            int v=a.child[e];a.child[e]=3;
            if(a.infer(back)==val)continue;
            a.child[e]=v;
            must(dep>0&&i<size);
            int ep=e-e%3+(e+h)%3;
            int r=extract(dest[i][e],Space::flip(direction[e]),dep-1,
                          (h+shift[e])%3,space.next(z,ep),16*id+ep+1);
            must(v==r);
        }
        for(int k=0;k<3;k++){
            int v=a.req[k];if(v==3)continue;
            a.req[k]=3;
            if(a.infer(back)==val)continue;
            a.req[k]=v;
            int j=(k+h)%3,l=0;
            C y=f.c+f.w[j]*z;
            if(v==1)for(int r=1;r<f.n;r++)if(real(y*f.normals[l])<real(y*f.normals[r]))l=r;
            f.obs.push_back({id,j,v-1,l});
        }
        return val;
    }
    template<class F> bool propose(C base,double eps,F test){
        f.eps=eps;
        active.clear();
        double bound=pow(1+abs(f.c)+eps,2);
        for(int i=0;i<size;i++){
            C x=pos(i,base);
            if(norm(x)>bound){
                for(int& r:masks[i].req)r=1;
                continue;
            }
            active.push_back(i);
            for(int k=0;k<3;k++)masks[i].req[k]=space.where(x,k);
        }
        for(int d=0;d<=MAXD;d++){
            Msg empty;empty.fill(1);
            layer[d].assign(size+1,empty);
            bool changes=false;
            for(int i:active){
                Mask a=read(i,-1,d);Msg& out=layer[d][i];
                if(!predict.fill(a,out.data())){
                    out.fill(3);
                    C x=pos(i,base);
                    for(int h=0;h<3;h++){
                        C y=f.c+conj(f.w[h])*x;
                        Point p{lround(H*real(y)),lround(H*imag(y))};
                        if(abs(p.x)>H||abs(p.y)>H)continue;
                        C z=C(double(p.x)/H,double(p.y)/H)-f.c;
                        f.obs.clear();
                        must(!extract(i,-1,d,h,z,0));
                        if(test(p,d))return true;
                        break;
                    }
                }
                if(d&&out!=layer[d-1][i])changes=true;
            }
            if(d&&!changes)break;
        }
        return false;
    }
};
#ifdef TEST_EDGE
#include "third_edge.hpp"
#endif
#ifdef TEST_CROP
#include "third_crop.hpp"
#endif
struct LatticeCover:Cover{
    LatticeCover(int sides):Cover(sides){limit=MAXD;}
    int lattice(const Box& b,I w,bool thorough=false){
        init(b,0.);
        int u=2*b.m[3]>=H;
        int axis=0;
        for(int a=1;a<=2;a++)if(abs(imag(s.t[0]*conj(s.w[a])))<
                                 abs(imag(s.t[0]*conj(s.w[axis]))))axis=a;
        C t=s.t[0]*conj(s.w[axis]);
        double error=abs(imag(t))+abs(double(b.m[3])/H-u);
        if(error>.003||abs(real(t))<.015||abs(real(t))>.9)return 0;
        Triangular g(s,u,axis);
        Box q=b;
        if(w>32)for(I& x:q.d)x/=4;
        if(!tab||tab->a!=b.m[3])tab.reset(new Trig(n,b.m[3]));
        I high=0;int level=0,success=0;Cert best;
        auto test=[&](Point p,int d){
            ++attempt[d];
            Cert k;
            if(!k.make(*tab,p,s.obs,q))return false;
            ++success;
            I lo=0,hi=H/4;
            while(lo+1<hi){
                I h=(lo+hi)/2;Box y=b;
                y.d={h,h,h,h/2};
                if(k.covers(y))lo=h;else hi=h;
            }
            if(lo>high)high=lo,best=std::move(k),level=d;
            return high>max(w*6,H/400)||success>=12;
        };
        for(int m:{4,8,16,32,64}){
            if(!thorough&&m>4)break;
            for(double margin:{.00085,.00038,.00014,.00005,.000015,0.}){
                if(!thorough&&margin<.00014)break;
                if(margin<.8*w/H&&margin>0)continue;
                int count=0;
                for(int i=0;i<m*m;i++){
                    int id=(i*119)% (m*m);
                    C z=g.step*((id%m+.17)+(id/m+.382)*s.w[1])/double(m);
                    if(g.propose(z,margin,test))break;
                    if(high&&++count>6)break;
                }
                if(high)break;
            }
            if(high)break;
        }
        if(!high)return 0;
        bool ok=best.covers(b);
        remember(best.seed,level);
        known.push_front(std::move(best));if(known.size()>256)known.pop_back();
        ++made;++hits[level];return ok?2:1;
    }
    int solve(const Box& b,I w){
        if(w<=H/500){
            Box q=b;
            if(w>32)for(I& x:q.d)x/=4;
            if(knownBox(q)){++thin;return 1;}
#ifdef TEST_CROP
            if(w<=1024)if(int r=Crop::search(*this,b,w))return r;
#endif
#ifdef TEST_EDGE
            if(int r=OnSide::propose(*this,b,w))return r;
#endif
            if(w<=256){
                int r=lattice(b,w);
                if(r)return r;
            }
        }
        int r=explore(b,w);
#ifdef TEST_CROP
        if(!r&&w<=32)if(int v=Crop::search(*this,b,w,true))return v;
#endif
        if(!r&&w<=32)return lattice(b,w,true);
        return r;
    }
    void visit(Box b,int dep){
        int r=0;
        for(int i=1;i<4;i++)if(b.d[i]*(1+(i==3))>b.d[r])r=i;
        I w=b.d[r]*(1+(r==3));
        if(leaves-shown>=50000){show(b,dep,w);shown=leaves;}
        if(3*abs(b.m[0])>2*H+3*b.d[0]){leaves++;return;}
        if(knownBox(b)||solve(b,w)==2){leaves++;return;}
#ifdef PRIME_TIGHT
        constexpr I smallest=4;
#else
        constexpr I smallest=8;
#endif
        if(b.d[r]%2||w<=smallest){
            show(b,dep,w);
            throw logic_error("unresolved box");
        }
        b.d[r]/=2;
        b.m[r]-=b.d[r]; visit(b,dep+1);
        b.m[r]+=2*b.d[r]; visit(b,dep+1);
    }
    void run(int k,int m){
        must(k>=0&&k<m&&m<=H/2&&H%(2*m)==0);
        visit({{0,0,0,(2*k+1)*H/(2*m)},{H,3*H,2*H,H/(2*m)}},0);
        printf("n=%d v=%d/%d boxes %lld  certificates %lld  cpu %.2f\n",n,k,m,(long long)leaves,(long long)made,double(clock())/CLOCKS_PER_SEC);
        for(int j=1;j<=MAXD;j++)if(attempt[j])printf(" %d:%lld/%lld",j,(long long)hits[j],(long long)attempt[j]);
        puts("");fflush(stdout);
    }
};
