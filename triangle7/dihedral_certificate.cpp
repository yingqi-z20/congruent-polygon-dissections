// Complete finite checks for dihedral.md. C++17, no external libraries.
// Build without -DNDEBUG. Every failure below aborts the certificate.
#ifdef NDEBUG
#error "This certificate uses assert."
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>

using namespace std;
using I = int64_t;
using Profile = array<int,7>;
using Vec = array<int,10>;
using Row = array<I,10>;
using Histogram = array<int,7>;
int mod(I x, int m=7) { int y=int(x%m); return y<0?y+m:y; }
int dot(const Vec& x,const Vec& y) {
    return inner_product(x.begin(),x.end(),y.begin(),0);
}
int mul(int a,int b) {
    // r^j has index j; r^j F has index j+6.
    return mod(a+(a<6?b:-b),6)+6*((a>=6)!=(b>=6));
}
string code(const Profile&p) {
    string s;
    for(int x:p)s+="0123456789AB"[x];
    return s;
}
bool canonical(Profile p) {
    for(int a:{0,2,4,6,8,10})for(int b=0;b<12;b++){
        Profile q;
        for(int j=0;j<7;j++)q[j]=mul(mul(a,p[j]),b);
        sort(q.begin(),q.end());
        if(q<p)return false;
    }
    return true;
}
Profile anchor(Profile p) {
    // Put two distinct equally handed motions first. Leave repeated
    // directions in the tail whenever possible, to reduce enumeration.
    int best=-1;Profile out{};
    for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)
    if(p[i]!=p[j]&&(p[i]<6)==(p[j]<6)){
        Profile q{p[i],p[j]};int at=2,score=0;
        for(int k=0;k<7;k++)if(k!=i&&k!=j)q[at++]=p[k];
        for(int a=2;a<7;a++)for(int b=2;b<a;b++)score+=(q[a]==q[b]);
        if(score>best){best=score;out=q;}
    }
    assert(best>=0); return out;
}
int val(int n) {
    assert(n);int a=0;
    while(n%7==0){n/=7;a++;}
    return a;
}
int norm(int x,int y,int z){return x*x+y*y+z*z-x*y-x*z-y*z;}
struct Cases {
    int total=0,classes=0,direct=0,same=0,klein=0,discard=0;
    array<int,4> singular{};
    vector<Profile> full,twist;
    void visit(Profile p){
        total++;
        if(!canonical(p))return;
        classes++;
        int n[12]{},a=0,b=0,c=0;
        for(int i:p){
            n[i]++;
            int e=i<6?1:-1,f=i%2?-1:1;
            a+=e;b+=f;c+=e*f;
        }
        auto W=[&](int j,int s){
            return norm(n[j]+s*n[j+3],n[j+2]+s*n[j+5],n[j+4]+s*n[j+1]);
        };
        int A=W(0,1)-W(6,1),B=W(0,-1)-W(6,-1);
        int type=abs(a)==7?0:abs(b)==7?1:abs(c)==7?2:3;
        if(!A||!B){singular[type]++;return;}
        if(type==0){direct++;return;}
        if(type==1){same++;return;}
        // Every canonical profile includes I. A Klein group has rotations
        // only in {0,3} and reflections only in one residue class mod 3.
        int ref=-1;bool small=true;
        for(int i:p)if(i<6)small&=(i%3==0);
        else{if(ref<0)ref=i%3;small&=(i%3==ref);}
        if(small){klein++;return;}
        int v;
        if(type==2){
            assert(A==B&&p[0]==0);
            for(int i:p)assert((i<6)==(i%2==0));
            v=1+val(a)+2*val(A);
        }else v=1+val(a)+val(b)+val(c)+2*(val(A)+val(B));
        if(v<3){discard++;return;}
        assert(v==3);
        (type==2?twist:full).push_back(p);
    }
    void generate(int i=0,int lo=0,Profile p={}){
        if(i==7){visit(p);return;}
        for(int j=lo;j<12;j++){p[i]=j;generate(i+1,j,p);}
    }
};

// N_0(t)=N(t), N_1(t)=N(rt). H(t)=2N_1(t)-N_0(t).
int coeff(int h,int d,int k){
    static const int table[6][2]={{1,0},{0,1},{-1,1},{-1,0},{0,-1},{1,-1}};
    return table[mod((h<6?1:-1)*(h+d),6)][k];
}
Vec exponent(int h,int j,bool horizontal) {
    Vec v{};
    if(j>=2)for(int l=0;l<2;l++){
        int x=coeff(h,0,l),y=coeff(h,1,l);
        v[2*j-4+l]=horizontal?2*y-x:x;
    }
    return v;
}
struct Term { Vec v;int c; };
struct Polynomial {
    vector<Term> terms;
    int mass=0;
    void add(const Vec&v,int c){if(c){terms.push_back({v,c});mass+=c;}}
    Histogram hist(const Vec&n) const {
        Histogram out{};
        for(const Term&t:terms)out[mod(dot(t.v,n))]+=t.c;
        return out;
    }
    vector<Row> gradients(const Vec&n) const{
        vector<Row> out(7);
        for(const Term&t:terms){
            auto&r=out[mod(dot(t.v,n))];
            for(int j=0;j<10;j++)r[j]+=t.c*t.v[j];
        }
        return out;
    }
};
struct Folds{
    Polynomial plus,minus;
    void build(const Profile&p,bool horizontal,bool twist=false){
        int count=twist?3:6,step=twist?2:1;
        int stabilizer=horizontal?9:6;
        map<Vec,array<int,2>> grouped;
        function<void(int,int,Vec,int,int)> rec;
        rec=[&](int i,int mask,Vec v,int s,int t){
            if(i==count){auto&g=grouped[v];g[0]+=s;g[1]+=t;return;}
            int h=i*step;
            for(int j=0;j<7;j++){
                int g=mul(h,p[j]);bool flip=g>=6;
                if(flip)g=mul(stabilizer,g);
                assert(g<6&&g%step==0);
                int col=g/step;
                if(mask>>col&1)continue;
                int sign=__builtin_parity(mask>>col)?-1:1;
                Vec w=exponent(h,j,horizontal);
                for(int k=0;k<10;k++)w[k]+=v[k];
                rec(i+1,mask|(1<<col),w,s*sign,t*sign*(flip?-1:1));
            }
        };
        rec(0,0,Vec{},1,1);
        for(auto&[v,x]:grouped){plus.add(v,x[0]);minus.add(v,x[1]);}
        assert(val(plus.mass)==2&&val(minus.mass)==1);
    }
};
bool constant(const Histogram&a){
    return all_of(a.begin(),a.end(),[&](int x){return x==a[0];});
}
bool divisible(const Histogram&a,int p){
    return all_of(a.begin(),a.end(),[&](int x){return x%p==0;});
}

// Only a handful of profiles reach this independent expansion of the
// full determinant. The rows are exact first moments grouped in F_7^2.
struct Full {
    Row first[7][7]{};
    int hist[7][7]{};
    void build(Profile p,const Vec&n,bool twist){
        vector<int> group;
        int pos[12];fill(pos,pos+12,-1);
        for(int h=0;h<12;h++)if(!twist||((h<6)==(h%2==0))){
            pos[h]=int(group.size());group.push_back(h);
        }
        int col[12][7]{},x[12][7]{},y[12][7]{};
        Vec w[12][7]{};
        for(int h:group)for(int j=0;j<7;j++){
            col[h][j]=pos[mul(h,p[j])];assert(col[h][j]>=0);
            w[h][j]=exponent(h,j,false);
            x[h][j]=dot(w[h][j],n);
            if(j>=2)for(int l=0;l<2;l++)y[h][j]+=coeff(h,1,l)*n[2*j-4+l];
        }
        function<void(int,int,int,int,Vec,int)> rec;
        rec=[&](int i,int mask,int a,int b,Vec v,int s){
            if(i==int(group.size())){
                a=mod(a);b=mod(b);hist[a][b]+=s;
                for(int k=0;k<10;k++)first[a][b][k]+=s*v[k];
                return;
            }
            int h=group[i];
            for(int j=0;j<7;j++){
                int k=col[h][j];if(mask>>k&1)continue;
                Vec z=v;for(int l=0;l<10;l++)z[l]+=w[h][j][l];
                rec(i+1,mask|(1<<k),a+x[h][j],b+y[h][j],z,
                    __builtin_parity(mask>>k)?-s:s);
            }
        };
        rec(0,0,0,0,Vec{},1);
    }
    bool append(vector<Row>&rows){
        for(int i=0;i<7;i++)for(int j=0;j<7;j++){
            if(hist[i][j]!=hist[0][0])return false;
            rows.push_back(first[i][j]);
        }
        return true;
    }
};

// Affine Gaussian elimination for z = n + 7u (mod 49).
struct System {
    bool good=true;
    int M[10][11]{};
    void add(const Row&w,I c){ // w.u + c = 0 (mod 7)
        int x[11];
        for(int j=0;j<10;j++)x[j]=mod(w[j]);
        x[10]=mod(c);
        for(int i=0;i<10;i++)if(x[i]){
            if(!M[i][i]){
                int inv=1;while(inv*x[i]%7!=1)inv++;
                for(int j=i;j<=10;j++)M[i][j]=x[j]*inv%7;
                return;
            }
            int a=x[i];
            for(int j=i;j<=10;j++)x[j]=mod(x[j]-a*M[i][j]);
        }
        if(x[10])good=false;
    }
    void exact(vector<Row> A,const Vec&n){
        int m=5764801; // 7^8. Only necessary conditions are extracted.
        for(auto&r:A)for(I&v:r)v%=m;
        int rank=0;
        while(m>=49&&rank<int(A.size())){
            int i=rank,col=10;
            for(;i<int(A.size());i++){
                col=0;while(col<10&&A[i][col]%7==0)col++;
                if(col<10)break;
            }
            if(i==int(A.size())){
                for(int j=rank;j<int(A.size());j++)for(I&v:A[j])v/=7;
                m/=7;continue;
            }
            swap(A[i],A[rank]);
            I x=inner_product(A[rank].begin(),A[rank].end(),n.begin(),I(0));
            if(x%7){good=false;return;}
            add(A[rank],x/7);
            for(int j=rank+1;j<int(A.size());j++){
                I b=A[j][col];
                for(int k=0;k<10;k++)
                    A[j][k]=(A[j][k]*A[rank][col]-A[rank][k]*b)%m;
            }
            rank++;
        }
    }
    void normalize(const Vec&n){
        for(int i=0;i<10;i++)if(n[i]){
            Row w{};w[i]=1;add(w,0);return;
        }
        assert(false);
    }
    void carries(const Polynomial&p,const Vec&n){
        Row a[7]{};I b[7]{};
        for(const Term&t:p.terms){
            int v=dot(t.v,n),q=mod(v);
            for(int j=0;j<10;j++)a[q][j]+=t.c*t.v[j];
            b[q]+=t.c*((v-q)/7);
        }
        for(int q=0;q<7;q++)add(a[q],b[q]);
    }
    vector<Vec> basis() const {
        assert(good);
        vector<Vec> out;
        for(int i=10;i>=0;i--)if(i==10||!M[i][i]){
            Vec v{};if(i!=10)v[i]=1;
            for(int j=i-1;j>=0;j--){
                int x=i==10?M[j][10]:0;
                for(int k=j+1;k<10;k++)x+=M[j][k]*v[k];
                v[j]=mod(-x);
            }
            out.push_back(v);
        }
        return out;
    }
};

// Given the affine space of possible u, test the second carry moments,
// then the full carry histograms. A block either vanishes or is constant
// modulo 7; testing residue classes q=0,1,2,3 alone already suffices.
struct Block {const Polynomial*p;bool zero;};
int mask2[7][7][7]{};
struct Lift {
    struct Atom{int q,c;Vec w;};
    vector<Vec> basis,solutions;
    vector<Atom> atoms;
    int Q[16][10][10]{},r=0,rows=0;
    bool zero[16]{};
    Vec b{},n{};
    I trials=0;
    void build(const vector<Block>&blocks){
        for(const Block&g:blocks){
            assert(rows+4<=16);
            for(const Term&t:g.p->terms){
                int a=dot(t.v,n),q=mod(a);
                if(q>3)continue;
                Vec w{};
                for(int i=0;i<=r;i++)
                    w[i]=mod(dot(t.v,basis[i])+(i==0?(a-q)/7:0));
                q+=rows;atoms.push_back({q,t.c,w});
                for(int i=0;i<=r;i++)for(int j=i;j<=r;j++)
                    Q[q][i][j]+=t.c*w[i]*w[j]*(i==j?1:2);
            }
            for(int j=0;j<4;j++)zero[rows++]=g.zero;
        }
        for(auto&q:Q)for(auto&v:q)for(int&x:v)x=mod(x);
    }
    void check(){
        int hist[16][7]{};
        for(auto&t:atoms){
            int a=0;for(int i=0;i<=r;i++)a+=t.w[i]*b[i];
            hist[t.q][a%7]+=t.c;
        }
        for(int q=0;q<rows;q++)for(int x:hist[q])
            if((x-(zero[q]?0:hist[q][0]))%7)return;
        Vec z{};
        for(int j=0;j<10;j++){
            int x=0;for(int k=0;k<=r;k++)x+=b[k]*basis[k][j];
            z[j]=n[j]+7*(x%7);
        }
        solutions.push_back(z);
    }
    void rec(int k){
        if(k<r){
            for(int x=0;x<7;x++){b[k]=x;rec(k+1);}
            return;
        }
        trials+=7;
        int allowed=127;
        for(int q=0;q<rows&&allowed;q++){
            int x=0,y=0;
            for(int i=0;i<r;i++){
                y+=Q[q][i][r]*b[i];
                for(int j=i;j<r;j++)x+=Q[q][i][j]*b[i]*b[j];
            }
            allowed&=mask2[x%7][y%7][Q[q][r][r]];
        }
        while(allowed){
            b[r]=__builtin_ctz(allowed);allowed&=allowed-1;check();
        }
    }
    void run(System&eq,const Vec&v,const vector<Block>&blocks){
        n=v;eq.normalize(n);
        for(auto&g:blocks)eq.carries(*g.p,n);
        if(!eq.good)return;
        basis=eq.basis();r=int(basis.size())-1;
        assert(r>=0&&r<=9);
        build(blocks);b[0]=1;
        if(r==0){trials=1;check();}
        else rec(1);
    }
};

// For h>1 the only extensions are scalar multiples of tiny vectors.
// Verify width < 42 and uniqueness for the induction in the manuscript.
void small_template(const Vec&z,const vector<Block>&blocks){
    for(int c=1;c<49;c++)if(c%7){
        int inv=1;while(inv*c%49!=1)inv++;
        Vec p{};
        for(int j=0;j<10;j++){p[j]=z[j]*inv%49;if(p[j]>24)p[j]-=49;}
        bool okay=true;
        for(auto&g:blocks){
            int lo=0,hi=0;
            for(auto&t:g.p->terms){
                int d=dot(p,t.v);lo=min(lo,d);hi=max(hi,d);
            }
            if(hi-lo>=42){okay=false;break;}
        }
        if(okay)return;
    }
    assert(false);
}

// Enumerate sorted projective residue vectors. The final coordinate can
// be filtered by evaluating the degree-two and degree-four moments modulo 7.
struct Eval {
    struct Op {int dst,src,e;};
    vector<Vec> mono[11];
    map<Vec,int> idx[11];
    vector<Op> ops[10];
    int mask4[16807]{};
    Eval(){
        for(int j=0;j<=10;j++){
            function<void(int,int,Vec)> rec=[&](int k,int left,Vec m){
                if(k==10){idx[j][m]=int(mono[j].size());mono[j].push_back(m);return;}
                for(int i=0;i<=left;i++){m[k]=i;rec(k+1,left-i,m);}
            };
            rec(j,4,Vec{});
        }
        for(int i=0;i<10;i++)for(int j=0;j<int(mono[i].size());j++){
            Vec m=mono[i][j];int e=m[i];m[i]=0;
            ops[i].push_back({idx[i+1].at(m),j,e});
        }
        for(int i=0;i<16807;i++)for(int x=0;x<7;x++){
            int v=0,q=i,p=1;
            for(int d=0;d<5;d++){v+=(q%7)*p;p=p*x%7;q/=7;}
            if(v%7==0)mask4[i]|=1<<x;
        }
        for(int x=0;x<7;x++)for(int y=0;y<7;y++)
        for(int z=0;z<7;z++)for(int t=0;t<7;t++)
            if((x+y*t+z*t*t)%7==0)mask2[x][y][z]|=1<<t;
    }
} eval;
struct Stats {
    I reps=0,screen=0,low=0,high=0,lifts=0,full=0,templates=0;
    void print()const{
        cout<<"  representatives "<<reps<<", moment filter "<<screen
            <<", h=1 "<<low<<", h>1 "<<high<<", lifts tested "<<lifts
            <<", full determinant "<<full<<", templates "<<templates<<"\n";
    }
};
struct Scan {
    Profile p;
    bool twist;
    Folds N,H;
    Vec n{};
    vector<array<int,8>> poly[10];
    Stats&st;
    Scan(Profile v,bool t,Stats&s):p(anchor(v)),twist(t),st(s){}
    void moment(const Polynomial&f,int d,int col){
        // Coefficient of prod n_j^{m_j} in sum c_v (v.n)^d.
        static const int fact[5]={1,1,2,6,24};
        for(int j=0;j<int(eval.mono[0].size());j++){
            const Vec&m=eval.mono[0][j];
            if(accumulate(m.begin(),m.end(),0)!=d)continue;
            int mult=fact[d],a[4],k=0;
            for(int l=0;l<10;l++){
                mult/=fact[m[l]];
                for(int x=0;x<m[l];x++)a[k++]=l;
            }
            I sum=0;
            for(const Term&t:f.terms){
                int x=t.c;
                for(int i=0;i<d;i++)x*=t.v[a[i]];
                sum+=x;
            }
            poly[0][j][col]=mod(mult*sum);
        }
    }
    void first_order(bool normal_minus_uniform){
        st.low++;
        vector<Row> rows=H.plus.gradients(n);
        if(twist){
            // The threefold group lacks -I. Only differences between
            // first moments are forced by the double cyclotomic root.
            for(int i=6;i>=0;i--)for(int j=0;j<10;j++)rows[i][j]-=rows[0][j];
            Full f;f.build(p,n,true);st.full++;
            if(!f.append(rows))return;
            System eq;eq.exact(rows,n);
            assert(!eq.good);return;
        }
        if(!normal_minus_uniform){
            auto aux=N.plus.gradients(n);
            rows.insert(rows.end(),aux.begin(),aux.end());
        }
        System eq;eq.exact(rows,n);
        if(!eq.good)return;
        Lift lift;
        lift.run(eq,n,{{normal_minus_uniform?&N.plus:&N.minus,true}});
        st.lifts+=lift.trials;
        if(lift.solutions.empty())return;
        Full f;f.build(p,n,false);st.full++;
        if(!f.append(rows))return;
        System more;more.exact(rows,n);
        if(!more.good)return;
        for(const Vec&z:lift.solutions){
            bool good=true;
            for(int i=0;i<10;i++){
                int x=more.M[i][10];
                for(int j=0;j<10;j++)x+=more.M[i][j]*((z[j]-n[j])/7);
                if(x%7)good=false;
            }
            assert(!good);
        }
    }
    void higher_order(){
        st.high++;assert(!twist);
        vector<Block> blocks{{&N.plus,true},{&N.minus,false},
                             {&H.plus,true},{&H.minus,false}};
        System eq;Lift lift;lift.run(eq,n,blocks);st.lifts+=lift.trials;
        if(lift.solutions.empty())return;
        assert(lift.solutions.size()==1);
        small_template(lift.solutions[0],blocks);st.templates++;
    }
    void check(){
        if(n==Vec{})return;
        st.screen++;
        auto hm=H.minus.hist(n);
        bool one=constant(hm),many=divisible(hm,7);
        if(!one&&!many)return;
        auto hp=H.plus.hist(n);
        one&=constant(hp);many&=divisible(hp,49);
        if(!one&&!many)return;
        if(twist){if(one)first_order(false);if(many)higher_order();return;}
        auto np=N.plus.hist(n),nm=N.minus.hist(n);
        if(one&&constant(np)&&(constant(nm)||divisible(nm,7)))first_order(constant(nm));
        if(many&&divisible(np,49)&&divisible(nm,7))higher_order();
    }
    void rec(int i,bool started){
        int lo=0;
        if(i>=2&&p[2+i/2]==p[1+i/2]&&(i%2==0||n[i-1]==n[i-3]))lo=n[i-2];
        int hi=started?6:1;
        if(i==9){
            st.reps+=hi+1-lo;
            int allowed=(1<<(hi+1))-(1<<lo);
            if(!twist){
                int code[8]{};
                for(int d=4;d>=0;d--)for(int j=0;j<8;j++)
                    code[j]=7*code[j]+poly[9][d][j]%7;
                for(int j:code)allowed&=eval.mask4[j];
            }
            while(allowed){
                n[i]=__builtin_ctz(allowed);allowed&=allowed-1;check();
            }
            return;
        }
        for(int x=lo;x<=hi;x++){
            n[i]=x;
            if(!twist){
                int pow[5]={1,x,x*x%7,0,0};
                pow[3]=pow[2]*x%7;pow[4]=pow[3]*x%7;
                auto&next=poly[i+1];
                fill(next.begin(),next.end(),array<int,8>{});
                for(auto op:eval.ops[i]){
                    int q=pow[op.e];
                    for(int l=0;l<8;l++)next[op.dst][l]+=q*poly[i][op.src][l];
                }
                if(i<8)for(auto&m:next)for(auto&y:m)y%=7;
            }
            rec(i+1,started||x);
        }
    }
    void run(){
        H.build(p,true,twist);
        if(!twist){
            N.build(p,false);
            for(int i=0;i<10;i++)poly[i].resize(eval.mono[i].size());
            int j=0;
            for(auto*f:{&H.plus,&H.minus,&N.plus,&N.minus})
                for(int d:{2,4})moment(*f,d,j++);
        }
        rec(0,false);
    }
};
int main(){
    Cases c;c.generate();
    assert(c.total==31824&&c.classes==579);
    assert((c.singular==array<int,4>{2,2,2,95}));
    assert(c.full.size()==23&&c.twist.size()==1);
    assert(c.direct==74&&c.same==28&&c.klein==23&&c.discard==329);
    cout<<"classes "<<c.classes<<" from "<<c.total<<" profiles\n"
        <<"nonsingular direct "<<c.direct<<", same sign "<<c.same
        <<", Klein "<<c.klein<<", valuation excludes "<<c.discard
        <<", twisted "<<c.twist.size()<<", full "<<c.full.size()<<"\n";
    for(bool t:{true,false}){
        Stats s;
        for(auto&p:t?c.twist:c.full){
            Scan(p,t,s).run();
            cout<<code(p)<<" verified at "<<double(clock())/CLOCKS_PER_SEC<<" s\n"<<flush;
        }
        s.print();
        if(t){
            assert(s.reps==16756980&&s.low==330&&s.high==0&&s.full==330);
        }else{
            assert(s.reps==627720935&&s.screen==164365);
            assert(s.low==54560&&s.high==16&&s.lifts==1327568135);
            assert(s.full==4&&s.templates==8);
        }
    }
    cout<<"All nonsingular cases excluded.\n";
}
