// A tiny remaining core after Markowitz pivots. Coefficients may be large.
 void inspect(){
   int m=0;
   for(int t=0;t<M;t++)if(R[t].pivot==-1){
     if(m++>=12)break;
     auto&r=R[t];ll lo=MAXABS,hi=0;int idx=-1;ll g=0;
     for(auto e:r.v){g=gcd(g,abs(e.x));hi=max(hi,abs(e.x));if(abs(e.x)<lo)lo=abs(e.x),idx=e.j;}
     cerr<<"inspect "<<t<<" len="<<r.v.size()<<" b="<<r.b<<" min="<<lo<<" at "<<idx<<" max="<<hi<<" gcd="<<g<<endl;
   }
 }
