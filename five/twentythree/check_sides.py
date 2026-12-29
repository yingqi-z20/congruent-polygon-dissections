"""Test the complete incoming bands against the one-sided normal lemma."""

from fractions import Fraction as Q
from pathlib import Path
from collections import Counter

root = Path(__file__).resolve().parents[2] / "复核记录" / "二十三边形" / "deep"
F = 1 << 20
H = 23 * F // 2
contacts = {}
for row in (root / "forms.txt").read_text().splitlines():
    j, d, k, e, *xs = map(int, row.split(" Y ")[0].split())
    contacts[j, d, k] = [x - e for x in xs]
count = Counter()
for row in (root / "stage7.txt").read_text().splitlines():
    s, t = row.split(" T ")
    j, d, i, _, _, _, *v = s.split()
    v = list(map(int, v))
    t = list(map(int, t.split()))
    a, b = [max(Q(p * F, h) for p, h in zip(v[e::3], v[2::3])) for e in (0, 1)]
    for l, r in zip(t[::2], t[1::2]):

        def conflict(u):
            return any(
                b + k * H <= l + q * F // 2 and r + q * F // 2 <= (k + 1) * H - a
                for q in contacts[int(j), int(d), int(i)]
                for k in range(-2 + u, 4, 2)
            )

        count["total"] += 1
        if conflict(0) and conflict(1):
            count["excluded"] += 1
            count[int(j)] += 1
for j in sorted(k for k in count if isinstance(k, int)):
    print(j, count[j])
print("total", count["total"], "excluded", count["excluded"])
