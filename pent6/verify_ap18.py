"""Additional small certificate for the 18-degree central displacement."""
from verify_ap5 import (Path, json, gzip, combinations, step, inside, number, cmp, show, contradiction)

def generate(s,L,U,S):
    idx={};sites={};clauses=[];pairs=set()
    def option(w,j,d):
        v=step(w,(j+d)%5,d)
        key=(w,j,d)
        if key not in idx:
            i=idx[key]=len(idx)+1
            for z in [(w,(j+s)%5),(w,(j-s)%5),(v,j)]:
                sites.setdefault(z,[]).append(i)
        return idx[key]
    for w,j in S:
        assert len(w)==4 and all(type(i)==int for i in w)
        assert type(j)==int and 0<=j<5
        w=tuple(w)
        assert inside(w,U,True)
        row=[]
        for d in (-1,1):
            v=step(w,(j+d)%5,-d)
            if inside(v,L,False):row.append(option(v,j,d))
            for k in ((j+s)%5,(j-s)%5):
                if inside(step(w,(k+d)%5,d),L,False):row.append(option(w,k,d))
        clauses.append(row)
    for ids in sites.values():
        for i,j in combinations(ids,2):pairs.add((-i,-j))
    return len(idx),clauses+sorted(pairs)

def check(s):
    src=Path(__file__).with_name('apangle-4-set-1.json.gz')
    blocks=json.loads(gzip.decompress(src.read_bytes()))
    reached=((0,0),1);total=0
    for l,u,S,proof in blocks:
        L=number(l);U=number(u)
        assert cmp(L,((0,0),1))>=0 and cmp(L,reached)<=0 and cmp(reached,U)<0
        n,clauses=generate(s,L,U,S)
        contradiction(n,clauses,proof)
        total+=len(proof)
        print('s',s,show(L),'<= lambda <',show(U),'rows',len(S),'additions',len(proof))
        reached=U
    assert cmp(reached,((0,1),1))>=0
    print('Verified',len(blocks),'intervals and',total,'RUP additions.')

if __name__=='__main__':check(1)
