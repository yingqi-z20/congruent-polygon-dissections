// Additional candidate points for LatticeCover. No clipping result is used
// in Cert::make: all proposed four-point tests must pass the original checks.
struct OnSide {
    struct Seg {
        double lo = 0, hi = 1;
        void cut(C z, C d, const Finder& f, double bound) {
            for (int i=0; i<f.n && lo<=hi; ++i) {
                double a = real(z*f.normals[i])-bound;
                double b = real(d*f.normals[i]);
                if (b>0) hi = min(hi,-a/b);
                else if (b<0) lo = max(lo,-a/b);
                else if (a>0) lo = 2;
            }
        }
    };
    static vector<pair<double,Point>> candidates(Finder& f, double margin) {
        vector<pair<double,Point>> best;
        const C next = polar(1.,2*pi/f.n);
#ifdef PRIME_TIGHT
        const double rad=1.-1.5/H;
#else
        const double rad=1.-32./H;
#endif
        for (int i=0; i<=f.n/2; ++i) {
            C p=polar(rad,2*pi*i/f.n);
            C z=p-f.c,d=p*(next-1.);
            // The two other rotated copies, then the triples produced
            // by the preimages of the two remaining placements.
            Seg sets[3];
            for (int k : {1,2})
                sets[0].cut(f.c+z*f.w[k],d*f.w[k],f,f.ap+margin);
            for (int side : {0,1}) {
                C a=f.r[side^1]*(z-f.t[side]), b=f.r[side^1]*d;
                for (int k=0;k<3;++k)
                    sets[side+1].cut(f.c+a*f.w[k],b*f.w[k],f,f.ap+margin);
            }
            auto less=[](Seg a,Seg b){return a.lo<b.lo;};
            if (less(sets[1],sets[0])) swap(sets[0],sets[1]);
            if (less(sets[2],sets[1])) swap(sets[1],sets[2]);
            if (less(sets[1],sets[0])) swap(sets[0],sets[1]);
            auto add=[&](double l,double r) {
                if (r<=l) return;
                C a=p+d*((l+r)/2.);
                Point q{lround(H*real(a)),lround(H*imag(a))};
                if (abs(q.x)<=H && abs(q.y)<=H)
                    best.push_back({r-l,q});
            };
            double l=0;
            for (Seg t:sets) if(t.lo<=t.hi) {
                add(l,t.lo);
                l=max(l,t.hi);
            }
            add(l,1.);
        }
        sort(best.begin(),best.end(),[](const auto& a,const auto& b) {
            return a.first>b.first;
        });
        return best;
    }
    static int propose(Cover& cover,const Box& b,I w) {
        Box q=b;
        if (w>32) for (I& h:q.d) h/=4;
        cover.init(b,0.);
        for(double margin:{double(w>32?w:4*w)/H,0.}) {
            auto points=candidates(cover.s,margin);
            cover.s.eps=margin;
            for(auto& item:points) {
                int r=cover.trial(item.second,1,b,q);
                if(r) return r;
            }
        }
        return 0;
    }
};
