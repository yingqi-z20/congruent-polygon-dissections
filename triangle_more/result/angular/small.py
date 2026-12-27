"""处理群阶中只含较小素数的余下项目。"""

from large import *


def q70(s, db):
    q = 70
    V = {x: sg for x, sg in db[s, 35].items() if passes(s, q, 35, sg)}
    assert V == {(0, 1, 34, 36, 69): (19951, 1)}
    assert not passes(5, q, 35, (19951, 1))
    return ("seventy",)


def small(s, q, db):
    if q == 70:
        return q70(s, db)
    p = max(d for d in divs(q) if phi[d] == d - 1)
    assert 11 <= p <= 47
    for r in divs(q):
        if r < 11 or phi[r] != r - 1 or q % (r * r):
            continue
        m = q
        while m % r == 0:
            m //= r
        while m % 7 == 0:
            m //= 7
        if ord7(m) % r and pow(7, r - 1, r * r) != 1:
            assert 3 * q // r < phi[q]
            return ("power", r)
    assert q % (p * p) and p >= 13
    n = q // (2 * p)
    assert 3 * q // p < phi[q]
    if not base_for(s, q, n, db):
        return ("merged",)
    C = 2 * n
    while C % 7 == 0:
        C //= 7
    left = [d for d in divs(C) if not delta(p, math.gcd(ord7(p), ord7(d)), s)]
    if 3 * (C + (p - 1) * sum(phi[d] for d in left)) * (2 * n // C) < phi[q]:
        return ("differences",)
    return ("explicit", p, n, left)


if __name__ == "__main__":
    db = read(sys.argv[1])
    data = json.load(open(sys.argv[2]))
    out = []
    counts = collections.defaultdict(collections.Counter)
    for s, q, k, *v in data:
        if k == "small":
            k, *v = small(s, q, db)
            print(s, q, k, *v, flush=True)
        out.append([s, q, k, *v])
        counts[s][k] += 1
    for s, v in counts.items():
        print(s, v)
    with open(sys.argv[3], "w") as f:
        json.dump(out, f)
