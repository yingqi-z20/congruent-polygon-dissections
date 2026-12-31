// Finer initial subdivisions for the large-order branch of prog.cpp.
// The base visit() and its checks are unmodified.
#include "common.hpp"
constexpr int Sides=AP_SIDES;
int main(int argc,char**argv){
   must(argc==6);
   int h=atoi(argv[1]),step=atoi(argv[2]),beta=atoi(argv[3]);
   int k=atoi(argv[4]),m=atoi(argv[5]);
   must(Sides<h&&h<3*Sides&&h!=27&&h!=30&&h!=36);
   Cover z(Sides,h,step,beta);
   z.run(k,m);
   return 0;
}
