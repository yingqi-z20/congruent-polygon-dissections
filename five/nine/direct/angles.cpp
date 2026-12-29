// Small rotation groups. No numerical computation on roots of unity.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <numeric>
using namespace std;
int phi(int x){
    int a=x;
    for(int i=2;i<=x;i++)if(x%i==0){
        a-=a/i;
        while(x%i==0)x/=i;
    }
    return a;
}
// w modulo e: an opposite pair and a regular triangle
bool split(const int *w,int e){
    int t[5];
    for(int i=0;i<5;i++)t[i]=w[i]%e;
    for(int i=0;i<4;i++)for(int j=i+1;j<5;j++)if(abs(t[i]-t[j])==e/2){
        int r[3],b=0;
        for(int k=0;k<5;k++)if(k!=i&&k!=j)r[b++]=t[k];
        if(r[0]!=r[1]&&r[0]!=r[2]&&r[1]!=r[2]&&
           (r[0]-r[1])%(e/3)==0&&(r[0]-r[2])%(e/3)==0)return true;
    }
    return false;
}
int main(){
    for(int n=6;n<420;n+=6){
        int lower=4*phi(lcm(n,9))/6;
        if(lower>8&&(lower-8)*lower>6*n)continue;
        for(int d:{3,9})if(n%d==0){
            int r=n/d,all=0,kept=0;
            for(int a=0;a<n;a++)for(int b=a;b<n;b++)for(int c=b;c<n;c++){
                if(gcd(gcd(gcd(r,a),b),c)!=1)continue;
                ++all;
                int w[]={0,r,a,b,c};
                bool Z[420]={};
                for(int j=0;j<3;j++){
                    int x=w[j+2],y=w[(j+1)%3+2],z=w[(j+2)%3+2];
                    int g=gcd(gcd(r,x),y-z),h=n/g;
                    if(h%6||(r/g%6!=2&&r/g%6!=4)||(r/g+x/g)%6
                       ||abs((y-z)/g)%6!=3)continue;
                    for(int i=h/6;i<n;i+=h)Z[i]=Z[n-i]=true;
                }
                for(int e:{6,18})if(n%e==0&&split(w,e)){
                    for(int j=1;j<e;j++)if(gcd(e,j)==1)Z[j*(n/e)]=true;
                }
                if(count(Z,Z+n,true)<lower)continue;
                kept++;
                if(!split(w,n)){
                    printf("UNRESOLVED m=%d d=%d %d %d %d\n",n,d,a,b,c);
                    return 1;
                }
            }
            printf("m=%d d=%d lower=%d checked=%d split=%d\n",n,d,lower,all,kept);
        }
    }
}
