"""把正三角形 3q 等分中的群等式编译为精确坐标证书，q 为不小于 3 的奇数。"""

from functools import cache
from dataclasses import dataclass
from math import gcd
import argparse
from pathlib import Path
import gzip
from itertools import product
from typing import NamedTuple

if not __debug__:
    raise RuntimeError("请启用 Python 断言")


class Op(NamedTuple):
    tag: str
    j: int
    a: int


@dataclass(frozen=True, eq=False)
class E:
    """可回放的等式 l = r。每步包含子推导、所在位置及是否倒放。"""

    l: tuple
    r: tuple
    steps: tuple = ()

    def rev(self):
        return self if self.l == self.r else E(self.r, self.l, ((self, 0, True),))

    def at(self, x=(), y=()):
        """加上左右文，并把两端化为没有整组相同字母的形式。"""
        if not x and not y:
            return self
        l, ls = reduce_word(x + self.l + y)
        r, rs = reduce_word(x + self.r + y)
        if l == r:
            return E(l, r)
        return E(
            l,
            r,
            tuple((x, 0, True) for x in reversed(ls))
            + ((self, len(x), False),)
            + tuple((x, 0, False) for x in rs),
        )

    def neg(self):
        return self.rev().at(inv(self.l), inv(self.r))

    def then(self, *L):
        if not L:
            return self
        a = self.l
        r = self.r
        steps = [] if self.l == self.r else [(self, 0, False)]
        for e in L:
            if r != e.l:
                raise AssertionError(("bad", r, e.l))
            if r != e.r:
                steps.append((e, 0, False))
            r = e.r
        return E(a, r, tuple(steps) if a != r else ())

    def stream(self, j=0, reverse=False):
        for t, k, r in reversed(self.steps) if reverse else self.steps:
            rev = r ^ reverse
            if isinstance(t, Op):
                yield Op(t.tag.swapcase() if rev else t.tag, j + k + t.j, t.a)
            else:
                yield from t.stream(j + k, rev)

    @cache
    def cost(self):
        return sum(1 if isinstance(t, Op) else t.cost() for t, _, _ in self.steps)


@cache
def reduce_word(z):
    a = []
    runs = []
    events = []
    for i in z:
        count = (runs[-1] if a and i == a[-1] else 0) + 1
        a.append(i)
        runs.append(count)
        if count == q:
            del a[-q:]
            del runs[-q:]
            events.append(Op("d", len(a), i))
    return tuple(a), tuple(events)


def rd(z):
    return reduce_word(z)[0]


def mul(*args):
    return rd(sum(args, ()))


@cache
def inv(z):
    v = []
    i = len(z)
    while i:
        j = i - 1
        while j and z[j - 1] == z[i - 1]:
            j -= 1
        v.extend((z[i - 1],) * (q - i + j))
        i = j
    return tuple(v)


def ident(a=()):
    x = rd(a)
    return E(x, x)


def raw(l, r, s, i):
    assert rd(l) == l and rd(r) == r
    return E(l, r, ((Op(s, 0, i % q), 0, False),))


def a(i):
    return (i % q,)


def u(i):
    return a(i * h) * m


def v(i):
    return a(i * h) * h


def b(i):
    return tuple((i - j) % q for j in range(m))


def g(i):
    return tuple((i - j) % q for j in range(q))


def B(i):
    return b(i) + a(i) * h


def d(i):
    return v(i) + u(i + 1)


@cache
def flat(j):
    return raw(a(j) * h, a(j + h) + a(j + 1) * m, "f", j)


@cache
def diag(j):
    return raw(b(j) + a(j + h), b(j + 1) + a(j + 1), "s", j)


@cache
def bmove(i):
    return flat(i).at(b(i)).then(diag(i).at((), a(i + 1) * m))


def shift(fn, word, i, j, step=1):
    """在等差下标的循环上，以较短方向串联同类等式。"""
    i %= q
    j %= q
    if i == j:
        return ident(word(i))
    r = gcd(step, q)
    assert (j - i) % r == 0
    n = q // r
    k = ((j - i) // r) * pow(step // r, -1, n) % n
    if k > n // 2:
        return shift(fn, word, j, i, step).rev()
    return fn(i).then(*(fn((i + j0 * step) % q) for j0 in range(1, k)))


def sb(i, j):
    return shift(bmove, B, i, j)


def C(i):
    return a(i) * m + b(i + h) + a(i + 1)


@cache
def alt_flat(i):
    return raw(a(i) * m + a(i + h), a(i + 1) * h, "b", i)


@cache
def alt_diag(i):
    return raw(a(i) + b(i + m - 1), b(i + h) + a(i + 1), "c", i)


@cache
def cmove(i):
    return alt_flat(i).at((), b(i + m)).then(alt_diag(i + 1).at(a(i + 1) * m))


def sc(i, j):
    return shift(cmove, C, i, j)


@cache
def L(i, t, c):
    # B_t V_{i+3} -> V_i C_c
    j = (i + 1) * h
    return (
        sb(t, j)
        .at((), v(i + 3))
        .then(flat(j % q).at(b(j), v(i + 3)), sc(i * h, c).at(v(i)))
    )


@cache
def R(i, t, c):
    # V_{i+3} B_t -> C_c V_i
    j = (i + 3) * h
    return (
        sb(t, i * h)
        .at(v(i + 3))
        .then(alt_diag(j % q).at(a(j) * m, v(i)), sc(j, c).at((), v(i)))
    )


@cache
def d_alt(i):
    return flat(((i - 1) * h) % q).at(u(i))


@cache
def d6(j):
    """从 B d_j = B d_{j-6} 消去左边的 B，见坐标说明。"""
    i = j - 3
    t = (i - 3) * h % q
    mid = (i + 2) * h % q
    c = i * h % q
    f = (i - 1) * h % q
    e = (
        L(i, t, c)
        .at((), u(i + 4))
        .then(
            L(i + 1, mid, c).rev().at(v(i) + u(i + 1), u(i + 4)),
            d_alt(i).rev().at((), B(mid)),
            R(i - 4, mid, f).at(u(i)),
            R(i - 3, t, f).rev().at(u(i), u(i - 3) + v(i - 4)),
            d_alt(i - 3).at(B(t)),
        )
    )
    e = e.at(inv(B(t)))
    assert e.l == d(j) and e.r == d(j - 6)
    return e


@cache
def du(i, j):
    return shift(d6, d, i, j, -6)


@cache
def upair(i, j):
    # u_i u_j -> u_{i-1} u_{j+1}
    e = du((i - 1) % q, (j + 1) % q).then(d_alt((j + 1) % q).rev()).at(u(i - 1), u(j))
    assert e.l == mul(u(i), u(j)) and e.r == mul(u(i - 1), u(j + 1))
    return e


@cache
def vpair(i, j):
    # v_i v_j -> v_{i+1} v_{j-1}
    return upair(j, i).neg()


@cache
def vgoal(i, j, target):
    fn = lambda k: vpair(k, (i + j - k) % q)
    wd = lambda k: mul(v(k), v(i + j - k))
    return shift(fn, wd, i, target)


def plan(start, final):
    """每条相邻边只选一次总转移量，动态规划它和相邻边的先后次序。"""
    d = []
    k = 0
    for x, y in zip(start[:-1], final):
        k = (k + y - x) % q
        d.append(k)
    dp = {True: (0, ())}
    for i in range(len(d)):
        row = {}
        for a, (cost, way) in dp.items():
            for b in (True,) if i == len(d) - 1 else (True, False):
                x = (start[i] - (d[i - 1] if i and a else 0)) % q
                y = (start[i + 1] + (0 if b else d[i + 1])) % q
                w = cost + vgoal(x, y, (x + d[i]) % q).cost()
                row[b] = min(row.get(b, (float("inf"), ())), (w, way + (b,)))
        dp = row
    cost, way = dp[True]
    order = []
    for i, v in enumerate(way):
        if v:
            order.append(i)
        else:
            continue
        while i and not way[i - 1]:
            i -= 1
            order.append(i)
    return cost, order, d


def pairs():
    """3 不整除 q 时，将下标序列化成 q 个 t 后跟 q 个 r。"""
    assert q % 3
    x = [-2 * (i // 2) % q for i in range(2 * q)]
    _, t, r, order, deltas = min(
        (score, t, r, order, deltas)
        for t, r in product(range(q), repeat=2)
        for score, order, deltas in [plan(x, [t] * q + [r] * q)]
    )

    def word(x):
        return rd(sum((v(i) for i in x), ()))

    eq = []
    for j in order:
        tx = (x[j] + deltas[j]) % q
        w = vgoal(x[j], x[j + 1], tx)
        eq.append(w.at(word(x[:j]), word(x[j + 2 :])))
        x[j], x[j + 1] = tx, (x[j + 1] - deltas[j]) % q
    e = ident(g(0)).then(*eq)
    assert x == [t] * q + [r] * q and not e.r
    return e.rev()


def triples():
    """3 整除 q 时，在 2q 个 v 因子上用三项消元法。"""
    assert q % 3 == 0
    k = q // 3
    x = [-2 * (i // 2) % q for i in range(2 * q)]
    eq = []

    def word(z):
        return rd(sum((v(i) for i in z), ()))

    def change(j, step):
        left = (x[j] + step) % q
        e = vgoal(x[j], x[j + 1], left)
        eq.append(e.at(word(x[:j]), word(x[j + 2 :])))
        x[j] = left
        x[j + 1] = (x[j + 1] - step) % q

    for offset in range(0, len(x), 6):
        change(offset + 2, -1)
        change(offset + 4, -1)
        change(offset + 3, 1)
    assert all(i % 3 == 0 for i in x)
    assert sum(x) % q == sum(i * w for i, w in enumerate(x)) % q == 0
    for j in range(len(x) - 2):
        r = x[j] // 3
        for _ in range(3 * min(r, k - r)):
            if r <= k // 2:
                change(j, -1)
                change(j + 1, 1)
            else:
                change(j + 1, -1)
                change(j, 1)
        assert x[j] == 0
    e = ident(g(0)).then(*eq)
    assert not any(x) and not e.r
    return e.rev()


def init(p):
    global q, h, m
    q = p
    m = q // 2
    h = m + 1
    for f in list(globals().values()) + [E.cost]:
        if hasattr(f, "cache_clear"):
            f.cache_clear()


def rule(o):
    tag, j, i = o
    f = tag.lower()
    if f == "d":
        l, r = a(i) * q, ()
    if f == "b":
        l, r = a(i) * m + a(i + h), a(i + 1) * h
    if f == "c":
        l, r = a(i) + b(i + m - 1), b(i + m + 1) + a(i + 1)
    if f == "g":
        l, r = g(i), g(i + 1)
    if f == "s":
        l, r = b(i) + a(i + h), b(i + 1) + a(i + 1)
    if f == "f":
        l, r = a(i) * h, a(i + h) + a(i + 1) * m
    return (r, l) if tag.isupper() else (l, r)


def walk(z, o):
    tag, j, i = o
    l, r = rule(o)
    assert 0 <= j and j + len(l) <= len(z) and z[j : j + len(l)] == l, (z, o, l)
    return z[:j] + r + z[j + len(l) :]


def erase(ops):
    """删去中途回到同一轮廓的循环。截断历史只影响压缩率。"""
    key = bytes if q < 257 else tuple
    state = ()
    stack = [key(state)]
    idx = {stack[0]: 0}
    path = []
    for o in ops:
        state = walk(state, o)
        z = key(state)
        if z in idx:
            k = idx[z]
            while len(path) > k:
                path.pop()
                del idx[stack.pop()]
        else:
            path.append(o)
            idx[z] = len(stack)
            stack.append(z)
            if len(path) > 65536:
                yield from path
                stack = [z]
                idx = {z: 0}
                path = []
    yield from path


def lower(ops):
    """反向局部操作改用正向棋子、整组字母插删和反向斜条 G（即 q−1 次正向）。"""
    for op in ops:
        tag, j, i = op
        if tag == "B":
            # a_{i+1}^h -> a_i^m a_{i+h}
            yield Op("D", j, i)
            yield Op("f", j + m, i)
            yield Op("d", j + h, (i + 1) % q)
        elif tag == "C":
            # 在左边插入 b_i 的逆元和 b_i，形成可移动的斜条。
            for k in reversed(range(m)):
                yield Op("D", j + (m - 1 - k) * (q - 1), b(i)[k])

            start = j + m * (q - 1)
            yield Op("G", start, (i - 1) % q)
            yield Op("s", start, (i - 1) % q)
            for k in range(m):
                yield Op("d", j + (m - 1 - k) * (q - 1), b(i)[k])
        elif tag == "F":
            yield Op("D", j, i)
            yield Op("b", j + h, i)
            yield Op("d", j + h, (i + 1) % q)
        elif tag == "S":
            for k, vv in enumerate(b(i + m)):
                yield Op("D", j + h + k, vv)
            yield Op("c", j + m, (i + 1) % q)
            yield Op("G", j, i)
            for k in reversed(range(m)):
                yield Op("d", j + h + k, b(i + m)[k])
        else:
            yield op


class Run(NamedTuple):
    tag: str
    pos: int
    size: int
    i: int
    advance: int


def schedule(ops):
    """把未用行始终保留为连续同色的一块，按需逐行滑动。"""
    H = z = 0
    for o in ops:
        z += q * ((o.tag == "D") - (o.tag == "d"))
        H = max(H, z)
    assert z == q
    H = max(H, 2 * q)
    runs = []
    gap = H
    cur = 0
    k = 0
    state = ()

    def vertical(j, num, start, end):
        if start == end or not num:
            return
        assert num >= q and num % q == 0 and j + num <= H
        d = (end - start) % q
        runs.append(Run("v", j, num, start, d))

    def move(j):
        nonlocal cur, k
        assert 0 <= j <= len(state) and H == len(state) + gap
        if gap:
            while cur > j:
                y = state[cur - 1]
                vertical(cur, gap, k, y)
                k = y
                cur -= 1
            while cur < j:
                y = state[cur]
                vertical(cur, gap, k, y)
                k = y
                cur += 1
        else:
            cur = j

    for o in ops:
        tag, j, i = o
        if tag == "D":
            assert gap >= q
            move(j)
            vertical(cur, q, k, i)
            cur += q
            gap -= q
            state = walk(state, o)
        elif tag == "d":
            if not gap:
                cur = j
                k = i
            if j < cur <= j + q:
                vertical(cur, gap, k, i)
                k = i
            else:
                if cur > j + q:
                    move(j + q)
                elif cur < j:
                    move(j)
                if cur == j + q:
                    vertical(j, q, i, k)
                else:
                    vertical(j + gap, q, i, k)
            cur = j
            gap += q
            state = walk(state, o)
        else:
            l, r = rule(o)
            assert 0 <= j and state[j : j + len(l)] == l
            if j < cur < j + len(l):
                move(j if 2 * (cur - j) <= len(l) else j + len(l))
            pos = j + (gap if cur <= j else 0)
            origin = i if tag != "G" else (i + 1) % q
            runs.append(
                Run(tag.lower(), pos, len(l), origin, q - 1 if tag == "G" else 1)
            )
            state = state[:j] + r + state[j + len(l) :]
    assert state == g(0)
    move(q)
    vertical(cur, gap, k, 0)
    return H, runs


def optimize(runs):
    out = []
    for r in runs:
        if out and r.tag in "vg" and r[:3] == out[-1][:3]:
            t = out.pop()
            assert (t.i + t.advance) % q == r.i
            d = (t.advance + r.advance) % q
            if d:
                out.append(t._replace(advance=d))
        else:
            out.append(r)
    return out


def cycle_opt(ops):
    """在长度 q 的 B 或 C 字上用正向闭环代换反向动作。"""
    current = ()
    macro = None

    def flush(macro):
        if macro is None:
            return
        x, j, a, d = macro
        for i in range(d % (2 * q)):
            r = a + i
            if x == "x":
                yield Op("s" if r % 2 else "f", j if r % 2 else j + m, (r // 2) % q)
            else:
                yield Op(
                    "c" if r % 2 else "b", j + m if r % 2 else j, ((r + 1) // 2) % q
                )

    for o in ops:
        tag, j, i = o
        m1 = None
        if tag in "fF" and j >= m and current[j - m : j] == b(i):
            m1 = ("x", j - m, 2 * i)
        if tag in "sS" and current[j + h : j + q] == a(i + 1) * m:
            m1 = ("x", j, 2 * i + 1)
        if tag in "bB" and current[j + h : j + q] == b(i + m):
            m1 = ("y", j, 2 * i)
        if tag in "cC" and j >= m and current[j - m : j] == a(i) * m:
            m1 = ("y", j - m, 2 * i - 1)
        if m1:
            kind, pos, r = m1
            start = (r + int(tag.isupper())) % (2 * q)
            direct = 1 if tag.islower() else -1
            if (
                macro
                and macro[:2] == (kind, pos)
                and (macro[2] + macro[3]) % (2 * q) == start
            ):
                macro = (*macro[:3], macro[3] + direct)
            else:
                yield from flush(macro)
                macro = (kind, pos, start, direct)
        else:
            yield from flush(macro)
            macro = None
            yield o
        current = walk(current, o)
    yield from flush(macro)


def layout(q, H, runs):
    """每个操作取满足全部行的最小横坐标，余下的间隙均可放水平直条。"""
    m = q // 2
    state = [0] * H
    for op, j, n, i, d in runs:
        if op in "vf":
            X = max(state[j : j + n])
            new = [X + d] * n
            if op == "f":
                new[0] += m
        elif op in "sg":
            X = max(state[j + k] + k for k in range(n))
            new = [X + d - k for k in range(n)]
            if op == "s":
                new[-1] += m
        elif op == "b":
            X = max(max(state[j : j + n - 1]), state[j + n - 1] + m)
            new = [X + 1] * n
        elif op == "c":
            X = max([state[j]] + [state[j + k] + k - m for k in range(1, n)])
            new = [X + m + 1 - k for k in range(n)]
        assert X % q == i
        state[j : j + n] = new
        yield (op, X, j, n, d)
    assert all(x % q == (-i if i < q else 0) % q for i, x in enumerate(state))


def make(p, outdir):
    if p < 3 or p % 2 == 0:
        raise ValueError("参数 q 应为至少 3 的奇数")
    init(p)
    proof = pairs() if p % 3 else triples()
    moves = tuple(lower(cycle_opt(erase(proof.stream()))))
    H, runs = schedule(moves)
    A = list(layout(p, H, optimize(runs)))

    def tail(X):
        return X[1] + (X[4] if X[0] in "vg" else p // 2 + 1)

    W = max(H, ((max(map(tail, A)) + p - 1) // p + 2) * p)
    name = outdir / f"{3 * p}.txt.gz"
    with (
        name.open("wb") as raw,
        gzip.GzipFile(
            filename="", fileobj=raw, mode="wb", compresslevel=6, mtime=0
        ) as f,
    ):
        f.write(f"{p} {H} {W}\n".encode("ascii"))
        for op, x, y, n, d in A:
            f.write(f"{op} {x} {y} {n} {d}\n".encode("ascii"))
    print(
        "q",
        p,
        "H",
        H,
        "W",
        W,
        "N",
        6 * (H // p - 1) * W,
        "runs",
        len(A),
        "file",
        name,
        flush=True,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", nargs="+", type=int)
    parser.add_argument("--out", type=Path, default=Path("."))
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    for p in args.q:
        make(p, args.out)
