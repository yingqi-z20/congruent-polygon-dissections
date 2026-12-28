"""定理 20 的有限部分。三个保向角度非等差时，逐组核对每个可行局部状态有真周期。"""

from math import gcd


def orbits(h):
    """保向角度约到 (0,a,b)，按单位群与平移取代表。"""
    units = [j for j in range(h) if gcd(h, j) == 1]
    reps = set()
    for a in range(1, h):
        for b in range(a + 1, h):
            if a*b*(a-b) % 3 == 0 or gcd(a, b, h) != 1:
                continue
            angles = [0, a, b]
            best = min(tuple(sorted((k-l)*j % h for k in angles))
                       for l in angles for j in units)
            reps.add(best[1:])
    reps.remove((1, 2))  # 三项等差，公差必生成整个 h 阶群
    return sorted(reps)


def patterns(h, a, b):
    """两组 h 行的精确覆盖。每个 q 占三行，每个空位变量占两行。"""
    rows = [0]*(2*h)
    columns = []

    def add(*indices):
        for r in indices:
            rows[r] |= 1 << len(columns)
        columns.append(sum(1 << r for r in indices))

    for s in (0, 1):
        for k in range(h):
            add(s*h + (k+a*(1-2*s)) % h, s*h + (k+b*(1-2*s)) % h, s*h+k)
    for k in range(h):
        add(k, h+k)

    # 同占一行的列不能同时选取。
    ban = []
    for c in columns:
        forbidden = 0
        for i in range(2*h):
            if c >> i & 1:
                forbidden |= rows[i]
        ban.append(forbidden)

    def visit(todo, used, choices):
        if not todo:
            yield used & ((1 << h)-1)
            return
        # 选未覆盖且候选项最少的一行，在它的全部可行列上分支。
        smallest = 5
        left = todo
        while left:
            x = left & -left
            candidates = rows[x.bit_length()-1] & choices
            size = candidates.bit_count()
            if size < smallest:
                smallest = size
                selected = candidates
                if size <= 1:
                    break
            left -= x
        while selected:
            y = selected & -selected
            col = y.bit_length()-1
            yield from visit(todo ^ columns[col], used | y, choices & ~ban[col])
            selected -= y

    yield from visit((1 << (2*h))-1, 0, (1 << (3*h))-1)


def verify(h, a, b):
    count = 0
    mask = (1 << h)-1
    periods = [j for j in range(1, h) if h % j == 0]
    for q in patterns(h, a, b):
        if not any((((q << j) | (q >> (h-j))) & mask) == q for j in periods):
            raise ValueError((h, a, b, q))
        count += 1
    return count


if __name__ == "__main__":
    for h in [*range(12, 43, 3), 48]:
        data = [(a, b, verify(h, a, b)) for a, b in orbits(h)]
        print(h, data)
