#include "pivot.hpp"
int main(int argc,char**argv){
 if(argc<4||argc>5)return 2;
 Save f;f.B=argc==5?atoll(argv[4]):6597069766656LL;
 assert(f.B>0&&!(f.B%2));
 if(getenv("FROMBIN"))f.loadbin(argv[1]);else f.read(argv[1]);
 if(f.pass(atoi(argv[2])))f.finishflags(string(argv[3])+".done");
 else {f.counts();f.serialize(argv[3]);}
}
