from math import gcd
def options(d,m):
 for s in range(d,1+8*m//d,d):
    L=s*m//d
    for b in range(1,s//2+1):
        a=s-b
        if gcd(a,b)!=1:continue
        A=[(x,(L-a*x)//b) for x in range(1+L//a) if (L-a*x)%b==0]
        if len(A)<2:continue
        A=[(x,y) for x,y in A if y<=2*A[-1][0] and x<=2*A[0][1]]
        if len(A)<2:continue
        yield a,b,A
if __name__=='__main__':
 for d in range(3,20,2):
    print(d,[(m,str(list(options(d,m)))) for m in range(1,4*d) if gcd(d,m)==1 and list(options(d,m))][:10])
