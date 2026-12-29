// Independent fallback for large mixed masks in the paired observer.
// At every branch reconstruct the available columns from scratch. Propagate
// zero rows to their mates before choosing the next unmatched row. The last
// unmatched row wins ties. No search cutoff can count as a contradiction.
// Geometric queries record only those bans that the original search
// actually needed. Ignoring these bans in the priority estimate avoids
// branching on long, unconstrained parts of that partial mask. They
// are still checked on every column before accepting a decision.
static bool geometric=false;
struct Restart {
    const Graph& g;
    using Bits = vector<unsigned char>;
    Bits used;
    const Bits& allowed;
    vector<int> order{0,1};

    explicit Restart(const Board& b):g(*b.g),used(b.used),allowed(b.allowed) {
        for(int j:g.hit[0]) if(j>=2&&used[j]&&!used[j^1]) order.push_back(j^1);
    }
    bool possible() {
        return search(geometric?Bits(g.n,1):allowed);
    }
    bool search(Bits live) {
        ++stats.nodes;
        for(int j=0;j<g.n;++j) if(live[j]) {
            for(int r:g.hit[j]) if(used[r]) live[j]=0;
        }
        auto available=[&](int r){
            auto [a,b,c]=g.inc[r];
            return live[a]+live[b]+live[c];
        };
        // An unused row with no choices forces its mate to be empty.
        for(bool changed=true;changed;) {
            changed=false;
            for(int i=0;i<g.m;++i) if(!used[i]&&!available(i)) {
                if(i<2 || used[i^1])return false;
                for(int j:g.inc[i^1])if(live[j]) {
                    live[j]=0;
                    changed=true;
                }
            }
        }
        int best=4,target=-1;
        for(auto p=order.rbegin();p!=order.rend();++p) if(!used[*p]) {
            int choices=available(*p);
            if(choices<best) best=choices,target=*p;
        }
        if(target<0) {
            check(used[0]&&used[1]);
            for(int r=0;r<g.m;r+=2)check(used[r]==used[r+1]);
            return true;
        }
        for(int j:g.inc[target]) if(live[j]&&allowed[j]) {
            size_t n=order.size();
            for(int r:g.hit[j]){
                check(!used[r]);
                used[r]=1;
                if(r>=2&&!used[r^1])order.push_back(r^1);
            }
            if(search(live)) return true;
            for(int r:g.hit[j]) used[r]=0;
            order.resize(n);
        }
        return false;
    }
};
