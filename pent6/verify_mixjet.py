"""Fourth-order rank certificate for mixed angles b=2,3.
Python 3.9+, standard library only. Run with assertions enabled.
"""
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

P = 1009
OMEGA = 374
assert all(P % x for x in range(2, isqrt(P)+1))
assert (1 + OMEGA + OMEGA**2) % P == 0


def inverse(x):
    return pow(x, -1, P)


def rref(rows, n):
    """Nonzero rows after reduction on the first n columns."""
    rows = [[x % P for x in row] for row in rows]
    pivot = 0
    for i in range(n):
        found = next((j for j in range(pivot, len(rows)) if rows[j][i]), None)
        if found is None:
            continue
        rows[found], rows[pivot] = rows[pivot], rows[found]
        scale = inverse(rows[pivot][i])
        r = rows[pivot] = [x * scale % P for x in rows[pivot]]
        for j, row in enumerate(rows):
            if j != pivot and row[i]:
                rows[j] = [(a - row[i]*b) % P for a,b in zip(row,r)]
        pivot += 1
        if pivot == len(rows):
            break
    return rows[:pivot]


def multiply(matrix, x):
    return [sum(a*b for a,b in zip(row,x)) % P for row in matrix]


def unit(i):
    return [int(i == j) for j in range(25)]


def equations(b, k, eps):
    # Blocks 0,...,4 are logarithmic changes of y,z,X,Z,D respectively.
    def index(block, i):
        return 5*block + i % 5

    eq = []
    for reflected in (False, True):
        direction = -1 if reflected else 1
        block = 3 if reflected else 2
        for i in range(5):
            exponent = eps*(1 - 2*(i == k)) if reflected else 1 - 2*(i == 0)
            for negative in (False, True):
                sign = -1 if negative else 1
                row = []
                for j, offset in enumerate((0,1,b)):
                    angular = i - direction*offset
                    last = j == 2
                    current = -sign if last else sign
                    v = unit(index(int(negative ^ last), angular))
                    if reflected:
                        v[index(4,angular)] = current
                    c = 1
                    if j:
                        v[index(block,i)] = current
                        c = pow(OMEGA, (exponent*current) % 3, P)
                    row.append((c,v))
                assert sum(c for c,v in row) % P == 0
                eq.append(row)
    # Product normalizations and parametrization log(y_0) = t.
    fixed = [[1]*10 + [0]*15]
    fixed += [[int(j//5 == block) for j in range(25)] for block in (2,3,4)]
    fixed.append(unit(0))
    return eq, fixed


def jets(b,k,eps,depth):
    eq, fixed = equations(b,k,eps)
    jacobian = [
        [sum(c*v[i] for c,v in row) % P for i in range(25)]
        for row in eq
    ] + fixed
    reduced = rref([row + unit(i) for i,row in enumerate(jacobian)], 25)
    assert [r[:25] for r in reduced] == [unit(i) for i in range(25)]
    inv = [r[25:] for r in reduced]
    vectors = [v for row in eq for c,v in row]
    constants = [c for row in eq for c,v in row]
    logs = []
    exps = [[1]*60]
    out = []
    for h in range(1, depth+1):
        # If E=exp(L) then h E_h = sum(j L_j E_{h-j}, j=1..h).
        residue = [
            sum(j*logs[j-1][i]*exps[h-j][i] for j in range(1,h)) * inverse(h) % P
            for i in range(60)
        ]
        rhs = [
            -sum(residue[j]*constants[j] for j in range(i,i+3)) % P
            for i in range(0,60,3)
        ] + [0]*4 + [int(h == 1)]
        v = multiply(inv, rhs)
        assert multiply(jacobian,v) == rhs
        log = multiply(vectors,v)
        logs.append(log)
        exps.append([(a+b) % P for a,b in zip(log,residue)])
        assert all(
            sum(exps[h][j]*constants[j] for j in range(i,i+3)) % P == 0
            for i in range(0,60,3)
        )
        out.append(v)
    return out


def projection(v):
    x,z,t = v[10:15],v[15:20],v[20:]
    return [
        [(x[(i+j)%5]+z[(i-j)%5]) % P for j in range(4)]
        + [(t[(i+j)%5]-t[(i-j)%5]) % P for j in (1,2)]
        for i in range(5)
    ]


def rank_tests(b):
    matrices = [projection(v) for v in jets(b,0,-1,4)]
    survivors = []
    ranks = []
    for mask in range(1,16):
        side = [0]+[(mask>>j)&1 for j in range(4)]
        rows = []
        for mat in matrices:
            for i in range(1,5):
                j = side.index(side[i])
                rows.append([a-b for a,b in zip(mat[i],mat[j])])
        table = rref(rows,6)
        ranks.append(len(table))
        if len(table) < 6:
            assert [r[:5] for r in table] == [unit(i)[:5] for i in range(5)]
            v = [(-r[-1]) % P for r in table] + [1]
            assert not any(multiply(rows,v))
            survivors.append((mask,v))
    print("b",b,"ranks",ranks)
    return survivors


def check():
    assert not rank_tests(2)
    remaining = rank_tests(3)
    assert [mask for mask,v in remaining] == [6,9,15]
    for k in range(4):
        v = jets(3,k,1,1)[0]
        mat = projection(v)
        difference = (sum(v[5:10]) - sum(v[:5])) % P
        print("k",k,"difference",difference)
        assert difference == (542,0,0,28)[k]
        valid = []
        for mask,vector in remaining:
            f = multiply(mat,vector)
            print(" mask",mask,"first coefficients",f)
            if len(set(f)) > 2:
                continue
            assert len(set(f)) == 2 and sum(set(f)) % P
            valid.append((mask,vector))
        remaining = valid
        assert [mask for mask,v in remaining] == [9,15]
    print("Verified.")


if __name__ == '__main__':
    check()
