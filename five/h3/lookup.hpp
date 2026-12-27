// 只加速浮点预选器。仍由 Local::impossible 和 Cert::covers 复核最终证书。
// 一行三位，每位用两比特记录允许取零和允许取一。五行只经 active 耦合。
struct Prediction {
   struct Line {
      unsigned char mask=0;
      unsigned char out[4][3]{};
   };
   Line top[64],low[64];
   static int pack(int a,int b,int c){return a+4*b+16*c;}
   static int allowed(int code,bool upper){
      int a=code&3,b=code/4&3,c=code/16;
      int z=a&b&1, one=((a&2)&&(b&1))||((b&2)&&(a&1));
      if(upper)return (z&c) | (((one&&(c&1))||(z&&(c&2)))?2:0);
      return (z?c:0) | ((one&&(c&2))?1:0);
   }
   Prediction(){
      for(bool upper:{false,true})for(int i=0;i<64;i++){
         Line& f=upper?top[i]:low[i];
         f.mask=allowed(i,upper);
         for(int j=0;j<(upper?3:2);j++)for(int a=1;a<=3;a++){
            int z=1<<(2*j),p=i&~(3*z);
            for(int bit:{1,2})if(allowed(p+z*bit,upper)&a)f.out[a][j]|=bit;
         }
      }
   }
   bool fill(const Local::Data &d,unsigned char* dst)const{
      const int*q=d.child;
      const Line& a=top[pack(q[0],q[1],q[2])];
      const Line& b=top[pack(q[3],q[4],q[5])];
      const Line& x=low[pack(q[6],q[9],d.req[0])];
      const Line& y=low[pack(q[7],q[10],d.req[1])];
      const Line& z=low[pack(q[8],q[11],d.req[2])];
      int p=a.mask&b.mask,r=x.mask&y.mask&z.mask;
      if(!(p&r))return false;
      for(int i=0;i<3;i++){
         dst[6+i]=a.out[b.mask&r][i];
         dst[9+i]=b.out[a.mask&r][i];
      }
      for(int i=0;i<2;i++){
         dst[3*i]=x.out[p&y.mask&z.mask][i];
         dst[3*i+1]=y.out[p&x.mask&z.mask][i];
         dst[3*i+2]=z.out[p&x.mask&y.mask][i];
      }
      return true;
   }
};
