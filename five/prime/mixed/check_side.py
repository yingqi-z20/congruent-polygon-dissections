"""Finite cross-check of the two-row sign test and nearest-pair counting.

The proof is analytic. This checks a family of integral grids and all
normal-marker subsets through p=35, without using angle-interval C++.
"""


def check(ok, *args):
    if not ok:
        raise ValueError(*args)


def signs(n):
    # 2n ticks in a turn, both steps even. No order restriction on them.
    # For each possible prototype angle x the j-th bit represents lambda=j.
    itr = range(2 * n)

    def sin(j):
        return 0 if j % n == 0 else 1 if j % (2 * n) < n else -1

    def distance(j):
        return min(j % (2 * n), -j % (2 * n))

    def bits(fn):
        return sum((1 << j) for j in itr if fn(j))

    same = [bits(lambda j: sin(j) == s) if s else 0 for s in (0, 1, -1)]
    pos = [bits(lambda j: sin(j + t) > 0) for t in itr]
    neg = [bits(lambda j: sin(j + t) < 0) for t in itr]
    ok_p = [bits(lambda j: distance(t - j) >= distance(-j)) for t in itr]

    def shift(mask, x):
        return (mask << x | mask >> (2 * n - x)) & ((1 << (2 * n)) - 1)

    def negative(x, t):
        s = sin(x + t)
        return 0 if not s else (pos if s > 0 else neg)[t % (2 * n)]

    checks = interior = 0
    for a in range(2, 2 * n, 2):
        for b in range(2, 2 * n - a, 2):
            h = (a + b) // 2
            l = min(h, n - h)
            # Reject x in the forbidden open subarc, also testing both
            # boundary values of lambda. If total step > n only the
            # central lambda interval in the supplement is claimed.
            upper = bits(lambda j: 0 <= j <= n if 2 * h <= n else l <= j <= n - l)
            lower = bits(
                lambda j: sin(j) <= 0 if 2 * h <= n else n + l <= j <= 2 * n - l
            )
            for x in itr:
                ma = negative(x, h)
                m0 = same[sin(x)]
                mb = negative(x, -h)
                pa = shift(ok_p[a], x)
                pb = shift(ok_p[-b], x)
                # At least one of ma,mb must be used unless m0 is chosen.
                allowed = m0 | (ma & mb) | (pa & mb) | (ma & pb)
                checks += 2 * n
                if l < x < n - l:
                    check(not allowed & lower, n, a, b, x, "upper")
                    interior += lower.bit_count()
                if n + l < x < 2 * n - l:
                    check(not allowed & upper, n, a, b, x, "lower")
                    interior += upper.bit_count()
    return checks, interior


def count(m):
    # Slot 0 is the contact near the real direction. A marker at k
    # forbids exactly the slots k+1,k+2. No diameter at m,m+1.
    choices = 0
    for suffix in range(1 << (m - 2)):
        markers = 1 | (suffix << 1)
        slots = (1 << (m + 2)) - 1
        for i in (m, m + 1):
            slots &= ~(1 << i)
        for k in range(m - 1):
            if markers >> k & 1:
                for i in (k + 1, k + 2):
                    slots &= ~(1 << i)
        check(slots.bit_count() + markers.bit_count() <= m, m, markers)
        choices += 1
    return choices


if __name__ == "__main__":
    for n in (11, 12, 19, 23, 24, 31, 48, 60, 72, 96):
        print("ticks", 2 * n, "quadruples and exclusions", *signs(n))
    print("marker subsets", sum(count(m) for m in range(5, 18)))
