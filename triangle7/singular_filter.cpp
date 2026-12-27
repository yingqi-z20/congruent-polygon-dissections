// Finite field filter for singular.md. Pipe stdout to singular_certificate.py.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
using namespace std;
int root[5]={1,2,4,8,16}; // fifth roots of unity in F_31
int inv[31]{};
struct Test {
    array<int,7> p{};
    // x[j][h] + r*y[j][h] = r^h t_j in F_25, r^2 = r - 1.
    int x[7][6]{}, y[7][6]{}, X[6]{}, Y[6]{};
    int total=0,survivors=0;
    int rank(int a,int b){
        int M[6][8]{};
        for(int h=0;h<6;h++){
            for(int j=0;j<7;j++)
                M[h][(h+p[j])%6]+=root[(a*x[j][h]+b*y[j][h])%5];
            M[h][6+h%2]=root[(a*X[h]+b*Y[h])%5];
        }
        int i=0;
        for(int j=0;j<8&&i<6;j++){
            int k=i;while(k<6&&M[k][j]%31==0)k++;
            if(k==6)continue;
            swap(M[i],M[k]);
            for(int l=i+1;l<6;l++){
                int q=M[l][j]*inv[(M[i][j]%31+31)%31]%31;
                for(int t=j+1;t<8;t++)M[l][t]=(M[l][t]-q*M[i][t])%31;
            }
            i++;
        }
        return i;
    }
    void rec(int id,int i,bool on){
        if(i==7){
            if(!on)return;
            total++;
            for(int h=0;h<6;h++){
                X[h]=Y[h]=0;
                for(int j=2;j<7;j++)X[h]+=x[j][h],Y[h]+=y[j][h];
                X[h]=X[h]*3%5;Y[h]=Y[h]*3%5; // 1/7 = 3 mod 5
            }
            for(int a=0;a<5;a++)for(int b=0;b<5;b++)
                if(rank(a,b)==6)return;
            survivors++;
            cout<<id<<" ";
            for(int j=2;j<7;j++)cout<<x[j][0];
            for(int j=2;j<7;j++)cout<<y[j][0];
            cout<<"\n";
            return;
        }
        // The first nonzero residue can be scaled to 1.
        for(int d=0;d<=(on?24:1);d++){
            x[i][0]=d%5;y[i][0]=d/5;
            for(int h=1;h<6;h++){
                x[i][h]=(5-y[i][h-1])%5;
                y[i][h]=(x[i][h-1]+y[i][h-1])%5;
            }
            rec(id,i+1,on||d);
        }
    }
};
int main(){
    for(int i=1;i<31;i++){
        int j=1;while(j*i%31!=1)j++;inv[i]=j;
    }
    Test a[2];
    a[0].p={0,2,4,0,3,0,3};
    a[1].p={0,2,4,0,3,2,5};
    for(int k=0;k<2;k++){
        a[k].rec(k,2,false);
        assert(a[k].total==406901);
        assert(a[k].survivors==(k==0?3724:2649));
        cerr<<"case "<<k<<" filtered "<<a[k].total<<" to "<<a[k].survivors<<"\n";
    }
}
