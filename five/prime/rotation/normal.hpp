// Optional half-plane test for an exact number of sides, with the seed
// direction at a vertex. Included after I, W, U, check() and up() in core.hpp.
#include <vector>
struct Normals {
    static constexpr I T=I(1)<<30;
    struct Dir{I a,b,h,j;};
    int n;
    vector<Dir> plane[6];
    static I co(I j,I d) {
        j%=2*d;
        if(j<0)j+=2*d;
        if(j>d)j=2*d-j;
        if(2*j>d)return -co(d-j,d);
        constexpr I M=I(1)<<40;
        I x=I(W(3141592653589793LL)*j*M/(W(d)*1000000000000000LL));
        I y=I(W(x)*x/M),v=M,s=M;
        for(int k=1;k<=10;k++) {
            v=I(W(v)*y/(W(M)*(2*k-1)*(2*k)));
            s+=(k%2?-v:v);
        }
        return s/(M/T);
    }
    void init(int sides) {
        check(sides>=31&&sides<=400);
        n=sides;
        I H=co(1,n);
        for(int k=0;k<6;k++){
            for(int l=0;l<n;l++){
                I j=(3+6*l-k*n+9*n)%(6*n)-3*n;
                I a=co(j,3*n),b=co(3*n-2*j,6*n);
                plane[k].push_back({a,b,a-H,abs(j)});
            }
            sort(plane[k].begin(),plane[k].end(),[](Dir a,Dir b){return a.j<b.j;});
        }
    }
    int locate(int k,I l,I r,I u,I v,I cmin,I cmax,I x) const {
        I h=max(abs(l),abs(r)),w=max(abs(u),abs(v));
        I limit=3*n;
        if(cmax*l>=-U*U/2)limit=min<I>(limit,(x+up(2*cmax*w))*n/U);
        I err=2*(h+w);
        bool all=true;
        for(const auto& q:plane[k]) {
            if(q.j>limit)break;
            I lo=q.a*(q.a>=0?l:r)+q.b*(q.b>=0?u:v)-err;
            I hi=q.a*(q.a>=0?r:l)+q.b*(q.b>=0?v:u)+err;
            if(W(q.h-4)*U*U+W(lo)*(lo>=0?cmin:cmax)>0)return -1;
            if(W(q.h+4)*U*U+W(hi)*(hi>=0?cmax:cmin)>=0)all=false;
        }
        return all?1:0;
    }
};
inline const Normals* normals(int n) {
    static Normals data[401]{};
    check(n>=31&&n<=400);
    if(!data[n].n)data[n].init(n);
    return &data[n];
}
