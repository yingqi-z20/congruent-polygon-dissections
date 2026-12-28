// Independently verify a K instruction. Its data are only out-of-polygon
// observations. Reconstruct all possible covers at a vertex from a graph
// on successive *pairs* of sites; no special six-mask table is needed.
struct RayFlag {
    int center, direction; // one step is 2h
};
using Option = vector<RayFlag>;
struct Directions {
    int h;
    array<vector<Option>,14> options{};
    I count=0;
    bool compatible(RayFlag a,RayFlag b)const{
        int d=(a.center-b.center)%(26*h);
        if(d<0)d+=26*h;
        if(d>0&&d<2*h)return a.direction==1&&b.direction==-1;
        if(d>24*h)return b.direction==1&&a.direction==-1;
        return true;
    }
    void add(int vertex, Option opt){
        for(int dir:{0,1}){
            bool ok=true;
            for(auto a:opt)for(auto b:opt)if(!compatible(a,b))ok=false;
            if(ok)options[2*vertex+dir].push_back(opt);
            for(auto&f:opt)f.direction*=-1;
        }
    }
    bool feasible(int jobs, Option& fixed){
        ensure(++count<=10000000,"direction search budget");
        if(!jobs)return true;
        int row=-1;
        vector<int> best;
        for(int j=0;j<14;j++)if(jobs&(1<<j)){
            vector<int> avail;
            for(int k=0;k<int(options[j].size());k++){
                bool ok=true;
                for(auto a:options[j][k])for(auto b:fixed)if(!compatible(a,b))ok=false;
                if(ok)avail.push_back(k);
            }
            if(avail.empty())return false;
            if(row<0||avail.size()<best.size()){best.swap(avail);row=j;}
        }
        for(int k:best){
            auto& opt=options[row][k];
            auto n=fixed.size();fixed.insert(fixed.end(),opt.begin(),opt.end());
            if(feasible(jobs^(1<<row),fixed))return true;
            fixed.resize(n);
        }
        return false;
    }
};

void corner(Frame f,const Transitions& graph,Stats& s,const Box& box){
    int h=f.h;
    ensure(h==9||h==12,"group for K");
    int beta=graph.orientation;
    std::array<std::array<Masks,13>,2> masks{};
    I n=read(0,10000);
    I v=(box.lo[3]+box.hi[3])/2;
    I rad=up(W(PI.hi)*std::max(v-box.lo[3],box.hi[3]-v),S);
    ensure(100*rad<H,"angle width at K");
    for(I l=0;l<n;l++){
        int vertex=int(read(0,12)),x=int(read(0,1));
        int kind=int(read(0,2)),k=int(read(0,h-1)),edge=int(read(0,12));
        vector<int> path;
        if(x)path.push_back(2*h);
        if(kind)path.push_back((kind-1)*h+k);
        Plane p(f,expand(f,0,0,path,k,vertex),v,edge,1);
        ensure(p.proves(box,rad),"K observation not strict");
        masks[x][vertex].limit(k,kind?kind-1:4,1);
    }
    s.observations+=n;s.planes+=n;s.checks+=n;
    // 13v/2 cannot be a multiple of 1/h. In every open cell of
    // this grid all pair comparisons agree with their midpoint.
    I start=13*h*box.lo[3]/(2*H),end=up(W(13)*h*box.hi[3],2*H);
    for(I c=start;c<end;c++){
        Directions d{h};
        for(int j=0;j<=6;j++){
            for(int side:{1,-1}){
                int i=side==1?j:(13-j)%13;
                Masks x=masks[1][i];
                x.limit(0,0,2);
                if(graph.feasible(x,h))
                    d.add(j,{{int(2*h*i-2*c-1),side}});
            }
            for(int k:{-1,0,1})for(int m:{-1,0,1}){
                Masks y=masks[0][j];
                int ka=k==0?beta:0,mb=m==0?1-beta:1;
                y.limit((k+h)%h,ka,2);y.limit((m+h)%h,mb,2);
                if(graph.feasible(y,h)){
                    int a=ka?-1:1,b=mb?-1:1;
                    d.add(j,{{a*(2*h*j+26*f.step*k),a},{b*(2*h*j+26*f.step*m),b}});
                }
            }
        }
        Option fixed;
        ensure(!d.feasible((1<<14)-1,fixed),"compatible vertex directions");
        ++s.tested;
    }
    ++s.corners;++s.leaves;
}
