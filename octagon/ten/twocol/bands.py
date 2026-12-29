"""Verify the initial and inductive windows in 同步点对.md."""
from itertools import product


def terms(i, u, j, k, a, d):
    def pair(e, t):
        return [(e, t, u, j, k), (e, t, u, j, k-e*u*a)]
    out = pair(1, i) + pair(-1, i+1) + [(-1, i+1, -u, j+u*i, k-u*d)]
    if i == 1:
        out += pair(-1, i) + pair(1, i-1) + [(1, i-1, -u, j+u*i, k+u*d)]
    return out


def bits(n):
    while n:
        t = n & -n
        yield t
        n -= t


class Cover:
    """Each selected unknown covers all equations containing it."""

    def __init__(self):
        self.columns = {}
        self.zero = set()
        self.full = 0

    def put(self, row, demand):
        assert len(set(row)) == len(row)
        if not demand:
            self.zero.update(row)
            return
        bit = self.full + 1
        self.full |= bit
        for t in row:
            self.columns[t] = self.columns.get(t, 0) | bit

    def finish(self):
        self.options = {b: [] for b in bits(self.full)}
        for t, mask in self.columns.items():
            if t not in self.zero:
                for b in bits(mask):
                    self.options[b].append(mask)
        self.calls = 0
        self.cache = set()

    def cover(self, todo):
        self.calls += 1
        if not todo:
            return True
        if todo in self.cache:
            return False
        best = None
        for b in bits(todo):
            opts = [m for m in self.options[b] if m & todo == m]
            if best is None or len(opts) < len(best):
                best = opts
                if len(best) <= 1:
                    break
        if any(self.cover(todo ^ m) for m in best):
            return True
        self.cache.add(todo)
        return False


def wanted(a, d, k):
    first, second = ((1, 3) if (a, d) == (3, 1) else (0, 4))
    for j, u, e in product((0, 1), (1, -1), (1, -1)):
        t = e, int(e < 0), u, j, k
        yield t, int(k % 5 == (first if u == e else second))


def check(a, d, start, bad=None):
    C = Cover()
    if start is None:
        r = 14 if (a, d) == (3, 2) else 10
        for i, u, j in product((0, 1), (1, -1), (-1, 0, 1)):
            for k in range(-r, r if j == -1 else 18):
                active = j == 1 or (j == 0 and (k >= 0 or (i, u) == (1, 1)))
                if j == -1:
                    active = (i, u) == (1, 1) and k >= 0
                C.put(terms(i, u, j, k, a, d), active)
    else:
        for i, u, j in product((0, 1), (1, -1), (0, 1)):
            for k in range(start-5, start+6):
                C.put(terms(i, u, j, k, a, d), True)
        for k in range(start-5, start):
            for t, value in wanted(a, d, k):
                C.put([t], value)
    if bad is not None:
        t, value = bad
        C.put([t], 1-value)
    C.finish()
    assert C.cover(C.full) == (bad is None)
    return C.calls


def main():
    if not __debug__:
        raise SystemExit("Do not disable assertions")
    for a, d in [(1, 2), (3, 1), (3, 2)]:
        for start in [None, 10, 11, 12, 13, 14]:
            tests = range(10) if start is None else [start]
            ok = check(a, d, start)
            counts = [check(a, d, start, v) for k in tests for v in wanted(a, d, k)]
            print(a, d, start, "witness", ok, "forced", len(counts),
                  "calls", sum(counts), "max", max(counts), flush=True)


if __name__ == "__main__":
    main()
