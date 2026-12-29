// Integer enumeration for the vertical shifts of the octagon ten-piece problem.
// Invoke via verify.py. All coordinates and determinants fit in 32 bits.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>

using namespace std;
#ifdef NDEBUG
#error "run with assertions enabled"
#endif

struct Point {
    int x,y;
    Point operator+(Point a) const { return {x+a.x,y+a.y}; }
    Point operator-(Point a) const { return {x-a.x,y-a.y}; }
    int det(Point a) const { return x*a.y-y*a.x; }
    int length() const { return gcd(x,y); }
    bool operator==(Point a) const { return x==a.x && y==a.y; }
};

using Pattern=array<Point,5>;
long long counts[7];

// Determine if two pairs have sums 0, w after translating the unused
// point to zero, or sums w,w or sums 2w,w.
bool paired(const Pattern &A) {
    Point sum{};
    for (Point p:A) sum=sum+p;
    for (int i=0;i<5;++i) for (int j=i+1;j<5;++j) {
        Point pair=A[i]+A[j];
        for (int k=0;k<5;++k) if (k!=i && k!=j) {
            if (pair==A[k]+A[k]) return true;
            if (pair+pair+A[k]==sum) return true;
            if (pair+pair+pair==sum+A[k]) return true;
        }
    }
    return false;
}

// Upper bound on the number of distinct torsion points, divided by two.
int upperBound(const Pattern &A) {
    int answer=2;  // four primitive fifth roots
    for (int i=0;i<5;++i) for (int j=i+1;j<5;++j) {
        int t[3],n=0;
        for (int k=0;k<5;++k) if (k!=i && k!=j) t[n++]=k;
        Point p=A[i]-A[j], q=A[t[1]]-A[t[0]], r=A[t[2]]-A[t[0]];
        int a=q.det(r), b=r.det(p), c=p.det(q);
        int d=gcd(gcd(a,b),c);
        if (d && a%(2*d)==0 && (b-c)%(3*d)==0) answer+=d;
    }
    return answer;
}

// Half the degree span of a resultant. Count only maximal edges
// oriented with the polygon to the left.
int required(const Pattern &A) {
    int sum=0,loss=0;
    for (int i=0;i<5;++i) for (int j=0;j<5;++j) if (i!=j) {
        Point u=A[j]-A[i];
        int top=0,zero=0;
        for (int k=0;k<5;++k) {
            int s=u.det(A[k]-A[i]);
            if (s<0) {top=-1;break;}
            if (!s) {
                ++zero;
                if ((A[k]-A[i]).length()+(A[k]-A[j]).length()!=u.length()) {
                    top=-1;
                    break;
                }
            }
            top=max(top,s);
        }
        if (top<=0) continue;
        sum+=top+u.det(A[i]);
        int first=-1,second=-1,cnt=0,mid=0;
        for (int k=0;k<5;++k) {
            int s=u.det(A[k]-A[i]);
            if (s==top) {first=second;second=k;++cnt;}
            if (s>0 && s<top) mid=s;
        }
        if (zero==2 && cnt==2) {
            int a=u.length(),b=(A[first]-A[second]).length(),g=gcd(a,b);
            assert(a!=b && mid>0 && mid%a==0 && top%a==0);
            if ((a/g)%2 && (b/g)%2) loss+=g*(min(mid,top-mid)/a);
        }
    }
    assert((sum-loss)%2==0);
    return (sum-loss)/2;
}

void test(const Pattern &A,int M) {
    ++counts[1];
    Point s{};
    for (Point v:A) s=s+v;
    int colors=0;
    for (Point v:A) colors|=1<<((s.det(v)%5+5)%5);
    if (colors!=31) return;
    ++counts[2];
    int g=M;
    for (Point p:A) for (Point q:A) g=gcd(g,p.det(q));
    if (g!=1) return;
    ++counts[3];
    if (paired(A)) return;
    ++counts[4];
    int upper=upperBound(A);
    if (3*upper<2*M) return;
    ++counts[5];
    int need=required(A);
    assert(need*3>=2*M);
    if (upper<need) return;
    ++counts[6];
    cout<<M<<" "<<upper<<" "<<need;
    for (Point p:A) cout<<" "<<p.x<<" "<<p.y;
    cout<<"\n";
}

int main() {
    for (int M=1;M<=200;++M) {
        for (int d=1;d<=M;++d) if (M%d==0) for (int c=0;c<d;++c) {
            int b=M/d;
            Point p={b,0},q={c,d};
            vector<Point> other;
            for (int y=-d;y<=d;++y) for (int x=-b-c;x<=b+c;++x) {
                Point r={x,y};
                if (r==p || r==q || r==Point{0,0}) continue;
                if (abs(q.det(r))<=M && abs((q-p).det(r-p))<=M)
                    other.push_back(r);
            }
            for (int i=0;i<int(other.size());++i) for (int j=0;j<i;++j) {
                ++counts[0];
                Point r=other[i],s=other[j];
                if (abs(r.det(s))>M || abs((r-p).det(s-p))>M ||
                    abs((r-q).det(s-q))>M) continue;
                test({Point{0,0},p,q,r,s},M);
            }
        }
    }
    for (int i=0;i<7;++i) cerr<<counts[i]<<(i==6?'\n':' ');
    return 0;
}
