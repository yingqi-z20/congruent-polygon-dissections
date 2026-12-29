"""Check the last square pair (353^2, 571^2). No external modules.
Use 'python3 -B last_square.py'. Matrices are untrusted change-of-basis hints.
"""
import gzip
from math import isqrt
from pathlib import Path

# Homomorphism table on the 30 orbits. It is verified by multiplication below.
P = (21, 19, 57, 88, 7, 51, 46, 16, 64, 93, 124, 14, 71, 38, 122,
     6, 59, 64, 77, 2, 18, 86, 100, 105, 102, 40, 16, 116, 72, 8)
FILE = Path(__file__).with_name("square571.txt.gz")


def require(condition):
    if not condition:
        raise ArithmeticError("invalid certificate or failed identity")


def inputs():
    for p in (353, 571, 131):
        require(all(p % a for a in range(2, isqrt(p)+1)))
    a, b = 353**2, 571**2
    vals = []
    for j in range(0, (b-1)//352+1, 2):
        y = b - 353*j
        if abs(y) <= a and (y-a)*(y+a) % 571 == 0:
            vals.append((j, y))
    require(vals == [(924, -131)] and (a-131) % 571 == 0 and (a+131) % 571 != 0)
    require({2*k*(131-38*k) for k in range(1, 131) if 38*k < 131} == {186,220,102})


def periods():
    # C_j is g^j H, H=<131> in the nonzero residues modulo 571.
    H = {pow(131, i, 571) for i in range(19)}
    require(len(H) == 19 and pow(131, 19, 571) == 1)
    C = [{x * pow(3, i, 571) % 571 for x in H} for i in range(30)]
    require(set.union(*C) == set(range(1,571)))
    require(pow(3, 30, 571) in H)
    require(all({571-x for x in C[j]} == C[(j+15)%30] for j in range(30)))
    require(sum(P) % 131 == 130)
    for i in range(30):
        for j in range(30):
            mult = [0] * 571
            for x in C[i]:
                for y in C[j]:
                    mult[(x+y)%571] += 1
            value = mult[0]
            for k in range(30):
                v = mult[next(iter(C[k]))]
                require(all(mult[x] == v for x in C[k]))
                value += v*P[k]
            require((value - P[i]*P[j]) % 131 == 0)


def masks():
    # Positions j and j+15 are opposite. Iterate one cyclic representative.
    for low in range(1 << 15):
        full = low + (((1 << 15) - 1 - low) << 15)
        if all(full <= ((full << j) | (full >> (30-j))) % (1 << 30) for j in range(1,30)):
            yield full


def equations(mask):
    return [[P[(j+i)%30]-19 for j in range(30)] for i in range(30) if (mask >> i) & 1]


def independent(rows):
    mat = [r[:] for r in rows]
    for i in range(len(mat)):
        k = next(j for j in range(30) if mat[i][j] % 131)
        inv = pow(mat[i][k], -1, 131)
        for t in range(i+1, len(mat)):
            u = mat[t][k]*inv % 131
            mat[t] = [(x-u*y) % 131 for x,y in zip(mat[t],mat[i])]


def dot(a, b):
    return sum(x*y for x,y in zip(a,b))


def factor(B):
    # Upper triangular entries of the successive fraction-free Schur complements.
    gram = [[dot(a,b) for b in B] for a in B]
    last = 1
    for i in range(30):
        p = gram[i][i]
        require(p > 0)
        for j in range(i+1, 30):
            for k in range(j, 30):
                q, r = divmod(p*gram[j][k] - gram[i][j]*gram[i][k], last)
                require(r == 0)
                gram[j][k] = q
        last = p
    require(last == 262**30)
    return gram


def exclude(g):
    # No pruning beyond the sum of nonnegative squares. R is the
    # remaining squared-length budget multiplied by the current pivot.
    def visit(i, R, tail):
        if i < 0:
            require(not any(tail))
            return 1
        pivot = g[i][i]
        prev = g[i-1][i-1] if i else 1
        offset = dot(tail, g[i][i+1:])
        bound = isqrt(R * prev)
        count = 1
        for v in range(-((bound+offset)//pivot), (bound-offset)//pivot + 1):
            R2, remainder = divmod(R*prev - (offset+pivot*v)**2, pivot)
            require(remainder == 0 and R2 >= 0)
            count += visit(i-1, R2, [v]+tail)
        return count

    return visit(29, 220*g[-1][-1], [])


def check():
    inputs()
    periods()
    calls = []
    with gzip.open(FILE, "rt", encoding="ascii") as inp:
        for mask in masks():
            require(int(inp.readline()) == mask)
            B = [list(map(int,inp.readline().split())) for _ in range(30)]
            require(all(len(v) == 30 for v in B))
            rows = equations(mask)
            require(len(rows) == 15)
            independent(rows)
            for v in B:
                require(all((v[i]+v[i+15]) % 2 == 0 for i in range(15)))
                require(all(dot(v,a) % 131 == 0 for a in rows))
            calls.append(exclude(factor(B)))
        require(inp.read() == "")
    require(len(calls) == 1096)
    print("353^2, 571^2: all masks verified")
    print("cyclic classes", len(calls), "nodes", sum(calls), "max", max(calls))
    print("nonzero solutions of squared length <= 220: 0")


if __name__ == "__main__":
    check()
