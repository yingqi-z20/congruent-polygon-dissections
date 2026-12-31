"""Independent cyclic bit-set search for pairs supported on opposite semicircles."""

from math import gcd
from pathlib import Path
from sys import argv


def search(h, a, b, found):
    k = h // 2
    full = (1 << h) - 1
    step = (1 << k) - 1

    def shift(s, r):
        return ((s << r) & full) | (s >> (h - r))

    def unshift(s, r):
        return (s >> r) | ((s << (h - r)) & full)

    def one(sign, l, r):
        A, B = (a, b) if sign == 1 else (h - a, h - b)
        # Signed coordinates for the two families of possible columns.
        # Take the union over d in [l,r]. Test each sign separately.
        H = (
            unshift((1 << (k + r - l)) - 1, r)
            if sign == 1
            else shift((1 << (k + r - l)) - 1, l + 1)
        )
        limit = 80 if l < r else 20000

        def dfs(P, M, p, m):
            nonlocal limit
            limit -= 1
            if limit < 0:
                return -1
            while 1:
                l1, l2, l3 = shift(p, A), unshift(p, B), m
                r1, r2, r3 = unshift(m, A), shift(m, B), p
                if (l1 & l2) | ((l1 | l2) & l3) | (r1 & r2) | ((r1 | r2) & r3):
                    return 0
                # p,m are mandatory, P,M are currently allowed.
                left, right = l1 | l2 | l3, r1 | r2 | r3
                if left == right:
                    return 1
                L1, L2, L3 = shift(P, A), unshift(P, B), M
                R1, R2, R3 = unshift(M, A), shift(M, B), P
                common = (L1 | L2 | L3) & (R1 | R2 | R3)
                if (left | right) & ~common:
                    return 0
                # Disallow any new column hitting a saturated or unavailable row.
                newP = (
                    p
                    | unshift(common & ~left, A)
                    & shift(common & ~left, B)
                    & (common & ~right)
                    & P
                )
                newM = (
                    m
                    | shift(common & ~right, A)
                    & unshift(common & ~right, B)
                    & (common & ~left)
                    & M
                )
                if newP != P or newM != M:
                    P, M = newP, newM
                    continue
                # Insert the sole possible source for any required row.
                p1 = (
                    p
                    | unshift(right & ~(L2 | L3), A)
                    | shift(right & ~(L1 | L3), B)
                    | (left & ~(R1 | R2))
                )
                m1 = (
                    m
                    | shift(left & ~(R2 | R3), A)
                    | unshift(left & ~(R1 | R3), B)
                    | (right & ~(L1 | L2))
                )
                if p1 == p and m1 == m:
                    break
                p, m = p1, m1
            z = left ^ right
            t = z & -z
            if t & left:
                ps = t & P
                ms = (shift(t, A) | unshift(t, B)) & M
            else:
                ps = (unshift(t, A) | shift(t, B)) & P
                ms = t & M
            while ps:
                v = dfs(P, M, p | (ps & -ps), m)
                if v:
                    return v
                ps &= ps - 1
            while ms:
                v = dfs(P, M, p, m | (ms & -ms))
                if v:
                    return v
                ms &= ms - 1
            return 0

        return dfs(step, H, 1, 0)

    def interval(l, r):
        ok = one(-1, l, r)
        if not ok:
            return
        ok2 = one(1, l, r)
        if not ok2:
            return
        if l == r:
            if min(ok, ok2) < 0:
                raise RuntimeError(("unresolved", h, a, b, l))
            found.append((h, a, b, l))
        else:
            mid = (l + r) // 2
            interval(l, mid)
            interval(mid + 1, r)

    for i in range(4):
        interval(i * h // 4, (i + 1) * h // 4 - 1)


if __name__ == "__main__":
    start, end = map(int, argv[1:3])
    if not 18 <= start <= end <= 3000 or start % 6 or end % 6:
        raise ValueError("order range")
    expected = [
        tuple(map(int, row.split()[:4]))
        for row in Path(argv[3]).read_text().splitlines()
    ]
    found = []
    groups = cases = 0
    for h in range(start, end + 1, 6):
        for a in range(1, h // 2):
            if gcd(a, 6) != 1:
                continue
            for b in range(a + 6, h - a, 6):
                if gcd(a, b, h) == 1 and 3 * (a + b) % h:
                    search(h, a, b, found)
                    groups += 1
                    cases += h
        block = [q for q in expected if start <= q[0] <= h]
        if block != found:
            raise RuntimeError(("mismatch", h, sorted(set(found) ^ set(block))))
        print(
            "h",
            h,
            "groups",
            groups,
            "cases",
            cases,
            "survivors",
            len(found),
            "matched",
            flush=True,
        )
