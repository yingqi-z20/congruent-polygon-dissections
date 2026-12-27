from pathlib import Path
s=Path('ha2.cpp').read_text()
feat=Path('ap10deep.cpp').read_text();agg=Path('ha3base.txt').read_text()
part=feat[feat.index('struct Z{'):feat.index('struct Bits{')]
s=s[:s.index('struct Solver{')]+part+agg+s[s.index('struct Solver{'):]
s=s.replace('struct Solver{','struct Solver{')
i=s.index(' Point move(');j=s.index(' // Test all partners')
s=s[:i]+s[j:]
i=s.index(' int allowed(');j=s.index(' bool segment(')
s=s[:i]+s[j:]
i=s.index(' int check(');j=s.index('\n};\nlong long counts',i)
s=s[:i]+""" int check(int gran){
   if(!vertices())return 1;
   Orbit orb(d,q);
   static bool saved=false;
   static Z hit;
   if(saved&&orb.bad(hit,4,16))return 7;
   if(!candidates(Point{-H,{}})||!centroid())return 5;
   for(int j=0;j<3;j++)if(orb.bad(vertex[j],3,8))return 2;
   if(gran>=2){
     if(!axes(gran))return 8;
     for(int j=0;j<3;j++)if(!segment(v[j],v[j+1]))return 4;
   }
   auto tryit=[&](Z p,int cap,int fuel){
       if(!orb.bad(p,cap,fuel))return false;
       hit=p;saved=true;return true;
   };
   if(gran>=2){
      for(int k:{4,5,3,6,2,7,8,9}){
         if(gran<8&&k!=4&&k!=3)continue;
         for(int j:{1,2,0}){
            Range t=one-Range(S>>k,S>>k);
            if(tryit(vertex[j].scale(t),1,10))return 4;
         }
      }
   }
   for(int g=2;g<=gran;g*=2){
      for(int j=0;j<3;j++)for(int i=1;i<g;i+=2){
        if(j==2&&2*i>g)continue;
        Z p=vertex[j].scale(nth(g-i,g)).plus(vertex[j+1].scale(nth(i,g)));
        if(tryit(p,2,9))return 3;
      }
   }
   if(gran>=16){
     for(int a=1;a<16;a++){
        for(int b=0;b<16-a;b++)for(int j:{0,1,2}){
           Z p=vertex[j].scale(nth(a,16)).plus(vertex[j+1].scale(nth(b,16)));
           if(tryit(p,2,12))return 7;
        }
     }
   }
   return 0;
 }"""+s[j:]
s=s.replace(' constants();',' constants();for(int i=0;i<5;i++)for(int j=0;j<5;j++)vertex[i].x[j]=v[(i+j)%5].x;')
s=s.replace('sum%100000==0','sum%10000==0')
s=s.replace(' if(argc>1)maxdepth',' if(argc>1)maxdepth')
Path('ha3.cpp').write_text(s)
