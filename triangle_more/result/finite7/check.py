"""从 angles.py 的输出出发逐一验证平移候选。"""

import sys, math, collections
import field as F
import negative as N

M = F.M


def fold(V):
    """平移原型再缩放后可否使非零平移成为单位根，且非零的项不超过五个。"""
    for x in V:
        if V.count(x) < 2:
            continue
        for y in V:
            if x == y:
                continue
            B = F.inv(y - x)
            W = [F.red(B * (v - x)) for v in V]
            if all(not w or F.red(w**M.m) == 1 for w in W):
                return True
    return False


def det(V):
    """按行展开 Laurent 行列式。用 1024 进位编码四维有符号指数。"""
    m = M.m
    den = math.lcm(*(int(x.denom()) for x in V))
    L = [F.red(x * F.zz**e) * den for x, e in zip(V, M.E)]
    terms = []
    for i in range(m):
        terms.append([])
        for t, e in zip(L, M.E):
            tt = F.red(t * F.zz**i)
            vec = [int(v) for v in tt.coeffs()]
            assert all(abs(v) * 2 * m < 1024 for v in vec)
            terms[-1].append(((i + e) % m, sum(v * 1024**p for p, v in enumerate(vec))))
    cur = {0: {0: 1}}
    for row in terms:
        nex = {}
        for mask, D in cur.items():
            for j, t in row:
                s = 1 << j
                if mask & s:
                    continue
                out = nex.setdefault(mask | s, collections.defaultdict(int))
                sign = 1 - 2 * ((mask >> j).bit_count() % 2)
                for a, v in D.items():
                    out[a + t] += sign * v
        cur = {k: {i: u for i, u in p.items() if u} for k, p in nex.items()}
    return list(cur.values())[0]


def char(V):
    """用模素数的代入值排除七次、四十九次极点。"""
    m = M.m
    den = math.lcm(*(int(x.denom()) for x in V))
    assert den % 7 and V[2] == 1 and m == 12
    bound = max(sum(abs(int(v * den)) for v in x.coeffs()) for x in V)
    assert 2 * 22 * bound < 7 * 294
    L = [F.red(x * F.zz**e) * den for x, e in zip(V, M.E)]
    for H in (7, 49):
        p, x = F.prime_root(H, 100)
        Z = [pow(x, j, p) for j in range(H)]
        for k in (0, 1):

            def functional(t):
                return sum(int(v) * pow(k, l, H) for l, v in enumerate(t.coeffs())) % H

            pairing = [
                [functional(F.red(F.zz ** (i + j))) % 7 for i in range(F.d)]
                for j in range(F.d)
            ]
            assert F.f.nmod_mat(pairing, 7).det()
            A = [[0] * m for _ in range(m)]
            for i in range(m):
                for t, e in zip(L, M.E):
                    tt = F.red(t * F.zz**i)
                    assert tt.denom() == 1
                    A[i][(i + e) % m] += Z[functional(tt)]
            if F.f.nmod_mat(A, p).det():
                break
        else:
            return False
    return True


def check(q, R, X):
    if F.setK(q, R, X):
        N.setup(q, R, X)
        P, _, S = N.pre()
        for H in N.eliminate(S):
            for V in N.solve(P, S, H):
                raise AssertionError((q, R, X, V))
        return "负号三元组", 0, 0, 0, 0
    count = [0, 0, 0, 0]
    typ = "两对正项同为 ω²" if M.V[2] == M.V[3] == M.V[5] else "其余正号三元组"
    for tpl in F.solve():
        V = F.vals(tpl)
        if not F.valid(V):
            count[0] += 1
        elif fold(V):
            count[1] += 1
        elif char(V):
            count[2] += 1
        else:
            assert not det(V)
            count[3] += 1
    return typ, *count


if __name__ == "__main__":
    stats = collections.defaultdict(lambda: [0] * 5)
    assert __debug__
    for line in sys.stdin:
        q, k, *U = map(int, line.split())
        R, X = U[:7], U[7:]
        typ, *counts = check(q, R, X)
        S = stats[q, typ]
        S[0] += 1
        for j, v in enumerate(counts, 1):
            S[j] += v
        print(q, k, *U, typ, *counts, flush=True)
    for t, S in stats.items():
        print(*t, *S, file=sys.stderr)
    print(
        "总表", *[sum(S[j] for S in stats.values()) for j in range(5)], file=sys.stderr
    )
