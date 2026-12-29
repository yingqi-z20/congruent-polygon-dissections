"""Exact elimination on the subspaces returned by transfer.py.
Use Python without -O. Coordinates for (a,b,z) are in the basis 1,sqrt(-3).
"""

from collections import Counter
from functools import cache
from math import comb
import flint
import sympy as S
from transfer import det, solve, representative, join, addrow
from bands import ctx, groups, q


def upoly(F):
    return sorted({h[-2] for h in F.to_dict()})


def restrict(rows):
    assert len(rows) <= 3
    x, X, y, Y, z, Z, q, p = ctx.gens()
    vec = []
    s = Z
    for k in range(3):
        for j in [1, -1]:
            vec.append(
                (2 if k < 2 else 1)
                * sum(
                    (r[2 * k] + r[2 * k + 1] * s * j) * v
                    for r, v in zip(rows, [x, X, y])
                )
            )

    def sub(A):
        B = A.compose(*(vec + [q, p]))
        D = Counter()
        for h, c in B.to_dict().items():
            v = list(h)
            v[5] %= 2
            D[tuple(v)] += int(c) * (-3) ** (h[5] // 2)
        return ctx.from_dict({h: int(c) for h, c in D.items() if c})

    return sub, vec


@cache
def ratio(d, i, s):
    # Coefficients of sqrt(-3)^s (t+sqrt(-3))^i (t-sqrt(-3))^(d-i).
    out = Counter()
    for a in range(i + 1):
        for b in range(d - i + 1):
            t = s + a + b
            out[d - a - b, t % 2] += (
                comb(i, a) * comb(d - i, b) * (-1) ** b * (-3) ** (t // 2)
            )
    return [(k, j, c) for (k, j), c in out.items() if c]


def components(U, L):
    if not U:
        return []
    D = [Counter(), Counter()]
    lo, hi = min(upoly(U)), max(upoly(U))
    for v, c in U.to_dict().items():
        assert (v[-2] - lo) % 2 == 0
        for k, j, t in ratio((hi - lo) // 2, (v[-2] - lo) // 2, v[5]):
            p0 = tuple(v[g] for g in L) + (k,)
            D[j][p0] += int(c) * t
    ctx = flint.fmpz_mpoly_ctx.get(tuple("xyz"[: len(L)]) + ("t",))
    return [ctx.from_dict(dict(E)) for E in D if any(E.values())]


def mon(n, d):
    if n == 0:
        yield ()
        return
    for i in range(d + 1):
        for t in mon(n - 1, d - i):
            yield (i,) + t


def closure(G, d=9, nmax=10):
    if not G:
        return []
    ctx = G[0].context()
    n = len(G[0].degrees())
    keys = sorted(mon(n, d), key=lambda k: (-sum(k), k[::-1]))
    ind = {k: j for j, k in enumerate(keys)}
    rel = G[:]
    t = ctx.gens()[-1]
    last = []
    for k in range(nmax):
        rows = []
        for g in rel:
            c = g.to_dict()
            for v in mon(n, d - g.total_degree()):
                if k > 0 and sum(v) > 1:
                    continue
                row = [0] * len(keys)
                for u, s in c.items():
                    h = tuple(x + y for x, y in zip(u, v))
                    row[ind[h]] = int(s)
                rows.append(row)
        K, _, r = flint.fmpz_mat(rows).rref()
        L = K.tolist()[:r]
        rel = []
        for row in L:
            g = ctx.from_dict({keys[j]: int(y) for j, y in enumerate(row) if y})
            g = g // g.content()
            for f in (t, t + 1, t - 1, t * t + 3):
                while not g % f:
                    g = g // f
            if g.is_constant():
                return [ctx.constant(1)]
            # Equations g=0 and g^2=0 are equivalent.
            if g.total_degree() == 2:
                for f, m in g.factor()[1]:
                    if m == 2:
                        g = f
            rel.append(g)
        if rel == last:
            break
        last = rel
    return rel


def target_spaces(ty):
    # z=2a real, z=2b real, z=2a=2 bar b, and (IV only) z=2 bar a=2b
    out = []
    for i in [0, 2]:
        out.append(
            join(
                (),
                [
                    tuple(2 * (j == i) - (j == 4) for j in range(6)),
                    tuple(int(j == i + 1) for j in range(6)),
                    (0, 0, 0, 0, 0, 1),
                ],
            )
        )
    for sign in [1] if ty == 2 else [1, -1]:
        out.append(
            join(
                (),
                [
                    (2, 0, 0, 0, -1, 0),
                    (0, 2, 0, 0, 0, -sign),
                    (0, 0, 2, 0, -1, 0),
                    (0, 0, 0, 2, 0, sign),
                ],
            )
        )
    return out


def conclusion(H, d, rows, l, goal):
    # Impose the resulting affine *linear* equations on the chart (coordinate l=1).
    # Their homogenizations have to imply one of the displayed target spaces.
    if not H:
        raise AssertionError("no equations")
    L = closure(H, d)
    C = ()
    n = len(rows)
    for g in L:
        if g.is_constant():
            assert g
            return "empty"
        if g.total_degree() != 1 or g.degrees()[-1]:
            continue
        a = [0] * n
        for k, v in g.to_dict().items():
            if sum(k) == 0:
                a[l] = int(v)
            else:
                b = k.index(1)
                a[b + (b >= l)] = int(v)
        C = addrow(C, a + [0] * (6 - n))
    vecs = representative(C)
    for i, goal_i in enumerate(goal):
        if all(
            sum(x * sum(b * j for b, j in zip(r, v)) for x, r in zip(u, rows)) == 0
            for v in goal_i
            for u in vecs
        ):
            return "plane" + str(i)
    raise AssertionError((L[-3:], C))


def zero(G):
    a, A, b, B, c, C = S.symbols("a A b B c C")

    def restrict0(f):
        return S.factor(
            sum(
                int(v) * S.prod(k**j for k, j in zip((a, A, b, B, c, C, q), h))
                for h, v in f.to_dict().items()
                if not h[4] and not h[5]
            )
        )

    for j, k in [(0, 0), (4, 1), (4, 2), (5, 1), (5, 2)]:
        print("z=0", j, k, restrict0(G[j][k]))


def check(ty):
    print("type", ty)
    D = det(ty)
    print("terms", len(D))
    subspaces = solve(D)
    print("spaces", len(subspaces))
    G = list(groups(ty))
    assert [len(L) for L in G] == [3, 3, 5, 5, 7, 5]
    zero(G)
    goal = target_spaces(ty)
    count = Counter()
    for A in subspaces:
        rows = representative(A)
        if not any(r[4] or r[5] for r in rows):
            count["z=0"] += 1
            continue
        sub, v = restrict(rows)
        for l, h in enumerate(v[4].degrees()[:3]):
            if not h:
                continue
            # In each nonzero chart divide the entire translation vector by
            # this coordinate. Omitting that exponent implements setting it to 1.
            L = [j for j in range(len(rows)) if j != l]
            eq = lambda R: [f for u in R for f in components(sub(u), L)]
            H = [f for f in eq(G[0] + G[2]) if f.degrees()[-1] == 0]
            assert conclusion(H, 6, rows, l, goal) == "empty"
            count["off excluded"] += 1
            if any(join(A, B) == A for B in goal):
                count["in target"] += 1
                continue
            H = eq(G[5] + G[4][:4])
            result = conclusion(H, 9 if len(L) == 2 else 11, rows, l, goal)
            count[result] += 1
    print("charts", dict(sorted(count.items())))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    check(2)
    check(4)
