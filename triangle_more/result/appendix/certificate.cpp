// C++17. 在内存中生成陪集推导并就地独立复核。编译时不能关闭断言。
#ifdef NDEBUG
#error "This checker requires assertions"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <deque>
#include <iostream>
#include <numeric>
#include <queue>
#include <set>
#include <string>
#include <utility>
#include <vector>

using namespace std;
using Word = vector<int>;
using Edge = pair<int,int>;
struct Node {
    int next[6]{};
    int parent = 0;
};

// 生成器用 0,1,2,3,4,5 表示 X,x,Y,y,W,w，小写表示逆元。
// 复核器自行列出原始关系，用独立的图折叠算法处理每一步。
class Checker {
    int q;
    vector<string> original;
    set<string> allowed;
    deque<Node> g;
    int steps = 0;

    int root(int u) {
        assert(0 < u && u < (int)g.size());
        while (g[u].parent != u) {
            g[u].parent = g[g[u].parent].parent;
            u = g[u].parent;
        }
        return u;
    }
    int step(int u, int x) {
        assert(0 <= x && x < 6);
        int v = g[root(u)].next[x];
        return v ? root(v) : 0;
    }
    // 每次只合并已证明相等的两个顶点。同标号出边的终点也必须相等。
    void identify(int a, int b) {
        vector<Edge> todo{{a,b}};
        while (!todo.empty()) {
            auto [s,t] = todo.back();
            todo.pop_back();
            s = root(s);
            t = root(t);
            if (s == t) continue;
            if (s < t) swap(s,t);
            g[s].parent = t;
            for (int x=0; x<6; ++x) if (int v = g[s].next[x]) {
                if (int w = g[t].next[x]) todo.emplace_back(v,w);
                else g[t].next[x] = v;
            }
        }
    }
    void add(int u, int x, int v) {
        u = root(u);
        v = root(v);
        assert(!step(u,x) && !step(v,x^1));
        g[u].next[x] = v;
        g[v].next[x^1] = u;
    }
public:
    explicit Checker(int q):q(q) {
        g.resize(2);
        g[1].parent = 1;
        add(1,0,1);                 // <X> 右乘 X 固定初始陪集
        original = {string(q,'X'),string(q,'Y'),"XXYYWW",
                    "XyyXYxxY","YwwYWyyW","WxxWXwwX"};
        for (string w : original) {
            for (int side=0; side<2; ++side) {
                for (int i=0; i<(int)w.size(); ++i) {
                    allowed.insert(w);
                    rotate(w.begin(),w.begin()+1,w.end());
                }
                reverse(w.begin(),w.end());
                for (char &x : w) x ^= 32;
            }
        }
    }

    // 推导仅有这两种操作。第一种把一个全新的顶点解释为某个已知陪集的像。
    void fresh(int u, int x, int v) {
        assert(v == (int)g.size());
        g.emplace_back();
        g.back().parent = v;
        add(u,x,v);
    }

    // 第二种在指定顶点读合法闭路。最多缺一条边，按两侧路径补边或合并端点。
    void loop(int u, const Word &w) {
        ++steps;
        string spelling;
        for (int x : w) spelling += string("XxYyWw").at(x);
        assert(allowed.count(spelling));
        int v = root(u);
        for (size_t k=0; k<w.size(); ++k) {
            int h = step(v,w[k]);
            if (h) {
                v = h;
                continue;
            }
            int r = root(u);
            for (size_t j=w.size(); j>k+1; --j) {
                r = step(r,w[j-1]^1);
                assert(r);
            }
            if (int z = step(r,w[k]^1)) identify(v,z);
            else add(v,w[k],r);
            return;
        }
        identify(v,u);
    }

    // 所有顶点都从初始陪集可达，并且表在每个生成元及其逆元下封闭。
    void finish() {
        int n = 0;
        for (int u=1; u<(int)g.size(); ++u) if (root(u)==u) {
            ++n;
            for (int x=0; x<6; ++x) {
                int v = step(u,x);
                assert(v && step(v,x^1)==u);
            }
            for (const string &w : original) {
                int v = u;
                for (char c : w) v = step(v,(int)string("XxYyWw").find(c));
                assert(v == u);
            }
        }
        assert(step(1,0) == root(1));
        assert(n == 2*q*q);
        cout << q << ',' << 3*q << ',' << n << ',' << g.size()-1 << ',' << steps << '\n';
    }
};

// 以下是证书生成器。复核器只接收 fresh 和 loop，不读取生成器的陪集表。
class Builder {
    Checker checker;
    deque<Node> g;
    vector<Word> rel, scan[6];
    queue<int> folds;
    queue<Edge> work;

    int root(int u) {
        if (g[u].parent == u) return u;
        return g[u].parent = root(g[u].parent);
    }
    void join(int u, int v) {
        u=root(u);
        v=root(v);
        if (u==v) return;
        if (u<v) swap(u,v);
        g[u].parent=v;
        folds.push(u);
    }
    void link(int u, int x, int v) {
        assert(!g[u].next[x] && !g[v].next[x^1]);
        g[u].next[x]=v;
        g[v].next[x^1]=u;
        work.emplace(u,x);
    }
    void merge(int a, int b) {
        join(a,b);
        while (!folds.empty()) {
            int u=folds.front();
            folds.pop();
            for (int j=0; j<6; ++j) if (int w=g[u].next[j]) {
                assert(g[w].next[j^1]==u);
                g[w].next[j^1]=0;
                g[u].next[j]=0;
                int l=root(u),r=root(w);
                if (int h=g[l].next[j]) join(h,r);
                else if (int h=g[r].next[j^1]) join(h,l);
                else link(l,j,r);
            }
        }
    }
    void scan_loop(int i, const Word &w, bool force=false) {
        int l=i,r=i;
        auto k=w.begin(),m=w.end();
        for (; k<m; ++k) {
            int t=g[l].next[*k];
            if (!t) break;
            l=t;
        }
        if (k==m) {
            if (l!=r) {
                checker.loop(i,w);
                merge(l,r);
            }
            return;
        }
        for (; m>k+1; --m) {
            int t=g[r].next[m[-1]^1];
            if (!t) break;
            r=t;
        }
        while (force && k+1<m) {
            int u=(int)g.size();
            g.emplace_back();
            g.back().parent=u;
            checker.fresh(l,*k,u);
            link(l,*k++,u);
            l=u;
        }
        if (k+1==m) {
            checker.loop(i,w);
            if (int h=g[r].next[*k^1]) merge(h,l);
            else link(l,*k,r);
        }
    }
    void propagate() {
        while (!work.empty()) {
            auto [u,j]=work.front();
            work.pop();
            if (g[u].parent!=u || !g[u].next[j]) continue;
            for (auto &w : scan[j]) {
                if (g[u].parent!=u) break;
                scan_loop(u,w);
            }
        }
    }
    static Word inverse(Word w) {
        reverse(w.begin(),w.end());
        for (int &x:w) x^=1;
        return w;
    }
public:
    explicit Builder(int q):checker(q) {
        g.resize(2);
        g[1].parent=1;
        link(1,0,1);
        for (int x:{0,2,4}) {
            int y=(x+2)%6;
            if (x!=4) rel.emplace_back(q,x);
            Word a={x,y+1}, b={y+1,x}, comm;
            for (Word t:{a,b,inverse(a),inverse(b)})
                comm.insert(comm.end(),t.begin(),t.end());
            rel.push_back(comm);
        }
        rel.push_back({0,0,2,2,4,4});
        for (const Word &w:rel) {
            for (Word a:{w,inverse(w)}) {
                const Word original=a;
                do {
                    scan[a[0]].push_back(a);
                    rotate(a.begin(),a.begin()+1,a.end());
                } while (a!=original);
            }
        }
    }
    void run() {
        propagate();
        for (int i=1; i<(int)g.size(); ++i)
            for (auto &w:rel) {
                if (g[i].parent!=i) break;
                scan_loop(i,w,true);
                propagate();
            }
        checker.finish();
    }
};

int main(int argc,char **argv) {
    cout << "q,k,cosets,nodes,closed_paths\n";
    auto run=[](int q) {
        assert(5<=q && q<=101 && gcd(q,6)==1);
        Builder(q).run();
    };
    if (argc==2 && string(argv[1])=="all") {
        for (int q=5; q<=101; ++q) if (gcd(q,6)==1) run(q);
    } else if (argc==1) {
        run(11);
        run(13);
    } else {
        for (int i=1; i<argc; ++i) run(atoi(argv[i]));
    }
}
