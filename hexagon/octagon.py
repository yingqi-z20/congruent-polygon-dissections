"""正八边形等宽折带的五次非交换多项式反证，证明见 octagon-word.zh.md。
仅使用 Python 3 标准库。多项式的系数属于 F_2，单项式是有序的下标元组。
"""
from collections import Counter
from functools import lru_cache
from itertools import product


def words(alphabet, lo, hi):
    return tuple(w for k in range(lo, hi+1) for w in product(alphabet, repeat=k))


# 三个字母记录原型路径，四个字母记录四维提升图上的实际行走方向。
PROFILE = words((1, 2, 3), 0, 4)
M = words(range(4), 0, 5)
BIT = {w: 1 << j for j, w in enumerate(M)}
SHIFTS = words(range(4), 1, 3)
ZERO = frozenset()


def add_column(basis, col):
    """按坐标从低位到高位找首个非零项。若秩增加，存入一列并返回 True。"""
    while col:
        pivot = col & -col
        if pivot not in basis:
            basis[pivot] = col
            return True
        col ^= basis[pivot]
    return False


def normal_form(basis, col):
    """沿所有主元消去。对给定的 basis 这是 F_2 线性映射。"""
    out = 0
    while col:
        pivot = col & -col
        if pivot in basis:
            col ^= basis[pivot]
        else:
            out |= pivot
            col ^= pivot
    return out


def correct_tail(delta, linear):
    """delta 的最低次数至少为 3。右乘 1+linear，丢掉五次及以上项。"""
    return delta ^ {u+v for u in delta if len(u) == 3 for v in linear}


def profiles():
    """枚举所有二次状态，以线性空间表示每个状态下高次项的变化。"""
    identity = frozenset({()})
    rep = {identity: identity}
    queue = [identity]
    basis = {}
    bits = {w: 1 << j for j, w in enumerate(PROFILE)}
    for state in queue:
        base = rep[state]
        for c in (1, 2, 3):
            after = base ^ {w+(c,) for w in base if len(w) < 4}
            other = frozenset(u for u in after if len(u) <= 2)
            if other not in rep:
                rep[other] = after
                queue.append(other)
            first = {u for u in other if len(u) == 1}
            delta = correct_tail(after ^ rep[other], first)
            add_column(basis, sum(bits[w] for w in delta))
    chosen = []
    for state in queue:
        linear = {u for u in state if len(u) == 1}
        diagonal = {u for u in state if len(u) == 2 and u[0] == u[1]}
        if (linear == {(1,), (3,)} and diagonal == {(1, 1), (2, 2)}
                and (1, 3) not in state):
            chosen.append((state, rep[state]))
    # 从修正后的误差恢复到原误差。这里最终状态的一次项固定。
    generators = []
    for pivot in sorted(basis):
        v = {w for w in PROFILE if bits[w] & basis[pivot]}
        generators.append(correct_tail(v, {(1,), (3,)}))
    cubic = [v for v in generators if min(map(len, v)) == 3]
    quartic = [v for v in generators if min(map(len, v)) == 4]
    size = len(rep), len(chosen), len(cubic), len(quartic)
    if size != (512, 4, 8, 24):
        raise ValueError(f"二次状态或误差空间计数有误 {size}")
    return chosen, cubic, quartic


@lru_cache(maxsize=None)
def image(i, flip, backwards, word):
    """计算路径单项式的像，与 X_i 作交换子，截到五次。"""
    out = {()}
    for letter in reversed(word) if backwards else word:
        j = i + (4-letter if flip else letter)
        # j >= 4 表示路径沿该坐标负向行走。
        powers = range(1, 5) if j >= 4 else (1,)
        new = set()
        for u in out:
            for length in powers:
                if len(u)+length <= 4:
                    new ^= {u + (j % 4,)*length}
        out = new
    return {(i,)+u for u in out} ^ {u+(i,) for u in out}


def relation(p, i, flip, backwards):
    ans = set()
    for word in p:
        ans ^= image(i, flip, backwards, word)
    return ans


def encode(poly):
    return sum(BIT[u] for u in poly)


def columns(p, include_long):
    """两类列分别是未乘额外单项式的同轴关系之差，以及左右乘得到的关系。"""
    for i in range(4):
        ref = relation(p, i, False, False)
        for flip, backwards in product((False, True), repeat=2):
            a = relation(p, i, flip, backwards)
            if flip or backwards:
                yield False, encode(a ^ ref)
            for w in SHIFTS:
                if not include_long and len(w) >= 2:
                    break
                for j in range(len(w)+1):
                    col = sum(BIT[w[:j]+u+w[j:]] for u in a if len(u)+len(w) <= 5)
                    yield len(w) >= 2, col


def verify(base, cubic, quartic):
    common = {}
    short = []
    for long_shift, col in columns(base, True):
        if long_shift:
            add_column(common, col)
        else:
            short.append(col)
    # 把所有四次误差的贡献都放入公共空间，得到必要条件。
    for v in quartic:
        for i in range(4):
            ref = relation(v, i, False, False)
            for f, r in ((True, False), (False, True), (True, True)):
                add_column(common, encode(ref ^ relation(v, i, f, r)))
    target = sum(BIT[(i, i, j, j)] for i in range(4) for j in range(4) if i != j)
    target = normal_form(common, target)
    short = [normal_form(common, c) for c in short]
    changes = [[normal_form(common, c) for _, c in columns(v, False)] for v in cubic]
    if len(short) != 140 or any(len(row) != len(short) for row in changes):
        raise ValueError("短列数有误")
    counts = Counter()
    for bits in product((False, True), repeat=len(cubic)):
        cols = short.copy()
        for use, row in zip(bits, changes):
            if use:
                cols = [a ^ b for a, b in zip(cols, row)]
        basis = {}
        for col in cols:
            add_column(basis, col)
        rank = len(common) + len(basis)
        if not add_column(basis, target):
            raise ValueError(f"外边界未被排除 {bits}")
        counts[rank] += 1
    return counts


def main():
    selected, cubic, quartic = profiles()
    total = 0
    for state, base in sorted(selected, key=lambda item: sorted(item[0])):
        counts = verify(base, cubic, quartic)
        label = (int((1, 2) in state), int((2, 3) in state))
        total += sum(counts.values())
        print(f"二次混合项 {label}，加入外边界前的秩和次数 {dict(sorted(counts.items()))}")
    print(f"共 {total} 组，加入外边界后秩均增加 1。")


if __name__ == "__main__":
    main()
