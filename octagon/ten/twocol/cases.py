from itertools import combinations,product
cases=[]
for n in (1,2):
 for A in combinations(range(5),n):
    X=''.join('0' if i in A else '1' for i in range(5))
    for S in product('+-',repeat=5):
       if S[0]=='-' or S==('+',)*5:continue
       s=''.join(S)
       t=s[::-1]
       if t[0]=='-':t=t.translate(str.maketrans('+-','-+'))
       if X+s > X[::-1]+t:continue
       cases.append(X+s)
if __name__=='__main__':print(*cases,sep='\n')
