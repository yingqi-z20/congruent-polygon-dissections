#pragma once
// Shared graph reconstruction for differential tests and replay of actual masks.
using Pos=pair<int,int>;
using Triple=array<int,3>;
static void check(bool p){if(!p)throw logic_error("local verification");}

// Build the graph in the opposite direction, starting at each inner row.
// Equivalence of two coordinates is tested by subtraction, without a
// fundamental domain or floor division.
struct Graph {
    int R, a, b, h;
    bool strip;
    int m, n, stop;
    vector<Pos> labels;
    vector<Triple> inc;
    vector<vector<int>> hit;
    vector<int> taken;
    bool equal(int x,int y)const{
        if(h)return (1LL*x*a+1LL*y*b)%h==0;
        if(strip)return x==y&&x%2==0;
        if(a)return x%a==0&&x/a*b==y;
        if(b)return !x&&y%b==0;
        return !x&&!y;
    }
    int distance(int x,int y)const{
        return strip?abs(x-y):(abs(x)+abs(y)+abs(x+y))/2;
    }
    int index(int x,int y)const{
        for(int i=0;i<int(labels.size());++i)
            if(equal(x-labels[i].first,y-labels[i].second))return i;
        return -1;
    }
    Graph(int r,int u,int v,int w,bool half,vector<Pos> const& xy,
          int inner,vector<Triple>const& rows,vector<Triple>const& cols)
       :R(r),a(u),b(v),h(w),strip(half),m(inner),n(cols.size()),labels(xy){
        for(int i=0;i<int(xy.size());i++){
            auto [x,y]=xy[i];
            check(index(x,y)==i);
            check((2*i<m)==(distance(x,y)<=R));
            check((2*i<n)==(distance(x,y)<=R+1));
        }
        // Every label in each of the three balls must have a representative
        // at least as close to zero as it is.
        int lim=R+3;
        for(int x=-lim;x<=lim;x++)for(int y=-lim;y<=lim;y++){
            int d=distance(x,y);
            if(d>R+2)continue;
            int id=index(x,y);
            check(id>=0&&distance(xy[id].first,xy[id].second)<=d);
        }
        for(int i=0;i<m;i++){
            auto [x,y]=xy[i/2];int s=i%2?-1:1;
            Triple t{2*index(x-s,y)+i%2,2*index(x,y-s)+i%2,i^1};
            check(t==rows.at(i));
            inc.push_back(t);
        }
        stop=m;
#ifdef OUTER
        stop=2*xy.size();
#endif
        hit.resize(n);taken.resize(stop);
        for(int j=0;j<n;j++){
            auto [x,y]=xy[j/2];int s=j%2?-1:1;
            Triple t{2*index(x+s,y)+j%2,2*index(x,y+s)+j%2,j^1};
            check(t==cols[j]);
            for(int row:t)if(row<stop)hit[j].push_back(row);
        }
    }
    bool add(int j){
        for(int i:hit[j])if(taken[i])return false;
        for(int i:hit[j])taken[i]=1;
        return true;
    }
    bool dfs(vector<unsigned char>const& allowed){
        int target=-1;
        for(int i=0;i<m;i+=2){
            if(!i&&!taken[0]){target=0;break;}
            if(taken[i]!=taken[i+1]){target=i+taken[i];break;}
        }
        if(target<0)return true;
        // Other pairs may be left entirely empty. No cached domain sizes,
        // no forbidden-column propagation, no budget, no work queue.
        for(int j:inc[target])if(allowed[j]&&add(j)){
            bool ok=dfs(allowed);
            for(int i:hit[j])taken[i]=0;
            if(ok)return true;
        }
        return false;
    }
    bool oracle(vector<unsigned char>const& allowed,bool X){
        fill(taken.begin(),taken.end(),0);
        if(X)check(allowed[0]&&add(0));
        return dfs(allowed);
    }
    void solution(vector<unsigned char>const& allowed,bool X,vector<int>const& sol){
        fill(taken.begin(),taken.end(),0);
#ifdef OUTER
        if(X)check(add(0));
#else
        if(X)check(sol.size()&&sol[0]==0);
#endif
        for(int j:sol)check(allowed.at(j)&&add(j));
        check(taken[0]);
        for(int i=0;i<m;i+=2)check(taken[i]==taken[i+1]);
    }
};
