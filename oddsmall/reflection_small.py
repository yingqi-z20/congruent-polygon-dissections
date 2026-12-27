"""定理 32，补算 p=11,13 时第 0、1 型的相邻奇异模式。"""
from itertools import combinations, combinations_with_replacement
from math import isqrt
from flint import nmod_mat
from reflection_certificate import MirrorBlock, e, r, z, vs, sp, norm, order, rays

if not __debug__:
    raise RuntimeError("请启用 Python 断言")


def first(i):
    b = MirrorBlock(i)
    # 在相邻的两个奇异模式 (j,j+1) 上取两个方向的一阶项。
    # j 与 j+1 的模六代表分别为 1 与 2。
    init = r**(-2+i)
    forms = []
    involution = {v: vs[k ^ 1] for k,v in enumerate(vs)}
    involution.update({e: 1-e, r: 1/r})
    for j,k in ((1,2),(2,1)):
        f = b.left(k)*b.term(j,int(j<k),int(j>k))*b.right(j)
        q = norm(f[0].subs(z, init))
        qq = norm(q.xreplace(involution))
        forms.append((q, qq))
    return forms


class Finite:
    def __init__(self, p):
        self.p = p
        self.mod = next(m for m in range(1001, 10000) if (m-1)%(6*p)==0 and
                        all(m%d for d in range(2, isqrt(m)+1)))
        m = self.mod
        self.R = next(k for k in range(2,m) if pow(k,p,m)==1)
        self.E = next(k for k in range(2,m) if (k*k-k+1)%m==0)
        self.cache = {}

    def terms(self, f, Z=1):
        if f not in self.cache:
            a, b = order(f,r)
            i, j = order(f,z)
            F = sp.Poly(sp.expand(f*r**(-a)*z**(-i)), *vs, r, z, e)
            m = self.mod
            out = []
            for t,c in F.terms():
                key = tuple(h for h,count in enumerate(t[:-3]) for _ in range(count))
                w = int(c.p)*pow(int(c.q),-1,m)*pow(self.R,int(t[-3]+a),m)*pow(self.E,t[-1],m)
                out.append((key,int(t[-2]+i),w % m))
            self.cache[f] = out
        row = {}
        for k,b,v in self.cache[f]:
            row[k] = (row.get(k,0)+pow(Z,b,self.mod)*v) % self.mod
        return row

    def deficiency(self, fs, degree):
        mons = {m:i for i,m in enumerate(combinations_with_replacement(range(6),degree))}
        rows = []
        for f in fs:
            if not any(f.values()):
                continue
            e0 = len(next(iter(f)))
            assert all(len(k)==e0 for k in f)
            for m in combinations_with_replacement(range(6),degree-e0):
                row = [0]*len(mons)
                for k,v in f.items():
                    row[mons[tuple(sorted(k+m))]] = v
                rows.append(row)
        return len(mons)-nmod_mat(rows,self.mod).rank()


def check(i,p,data):
    ring = Finite(p)
    adj = first(i)
    vector = {v:sp.sympify(t)for v,t in zip(vs,rays[i])}
    nonzero={j for j,pair in enumerate(adj) if any(norm(f.xreplace(vector)) for f in pair)}
    assert nonzero == {i}
    # 每个 l 对应一个二阶块，删除两处与额外奇异模式相邻的块。
    special = ((-2+i)*pow(6,-1,p))%p
    mirror = lambda l: (-l-i)%p
    regular = set(range(p)) - {special, mirror(special)}
    assert len(regular)==p-2
    block = {l:[ring.terms(data[label],pow(ring.R,6*l,ring.mod))
                for label in ((-1,-1),(-1,1),(1,-1),(1,1))] for l in regular}
    common = [ring.terms(f)for label,f in data.items()if label in ('area','length','three')]
    counts={}
    for k in range(3):
        t = p-2-8+2*k
        # 该数量已足以直接用全部方块多项式恒等式时无需再验。
        if t > (2 if i==0 else 4):
            continue
        # 按镜像封闭，可只取含 t 个块的镜像封闭集的极小者。
        sets={frozenset(s)|frozenset(map(mirror,s))for s in combinations(regular,t)}
        minimal=[s for s in sets if not any(u<s for u in sets)]
        for active in combinations(range(2),k):
            base=common+[ring.terms(f)for j,pair in enumerate(adj)if j not in active for f in pair]
            for chosen in sorted(minimal,key=sorted):
                eq=base+[f for l in chosen for f in block[l]]
                # t=1 时，若只有自配块为零，余八块必须各为秩一。
                extra = t == 1 and len(chosen) == 1
                if extra:
                    # 排除其他任何正规零块后，两个被删双块的非对角项必须全为零。
                    for l in (special,mirror(special)):
                        Z=pow(ring.R,6*l,ring.mod)
                        eq.extend(ring.terms(data[label],Z)for label in ((1,-1),(-1,1)))
                need=int(nonzero<=set(active))
                d=ring.deficiency(eq,3)
                assert d==need, (i,p,active,chosen,d,need)
                counts[k,need]=counts.get((k,need),0)+1
    print('small',i,p,ring.mod,ring.E,ring.R,counts,flush=True)


if __name__=="__main__":
    for i in (0,1):
        data = dict(MirrorBlock(i).items())
        for p in (11,13):
            check(i,p,data)
