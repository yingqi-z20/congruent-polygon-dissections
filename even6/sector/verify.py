"""用有理数与整数核对扇区模型的比例限制。Python 3.9+，仅依赖标准库。"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product

P = 1009
BITS = (0, 1)


def states(kind, w):
    """每个动作编码成（半径在对中的位置，平移量，是否反射）。"""
    both = [(0, 0), (1, 0)]
    patterns = []
    if kind == 'A':
        extra = list(product(BITS, [1], BITS))
        for a, b in product(BITS, repeat=2):
            for k in range(5):
                for xs in combinations(extra, k):
                    yield ((0, 0, a), (1, 0, b)) + xs
    elif kind == 'B':
        patterns.append(both)
        for j, e in product(BITS, repeat=2):
            yield ((j, 0, e), (j, 1, 0), (j, 1, 1))
        yield tuple(product(BITS, [1], BITS))
    elif kind == 'C':
        patterns.append(both)
        for j in BITS:
            patterns.append([(0, 2), (1, 2), (j, 1)])
    elif kind == 'D':
        patterns.extend([both, [(0, w), (1, w), (0, w-1), (1, w-1)]])
    elif kind == 'E':
        for j in BITS:
            patterns.append([(j, 0), (j, 3), (1-j, 2)])
        patterns.append(both + [(0, 1), (1, 1)])
    else:
        raise ValueError(kind)
    for pat in patterns:
        for signs in product(BITS, repeat=len(pat)):
            yield tuple((j, s, e) for (j, s), e in zip(pat, signs))


def area_pair(x, y):
    a = sum(e == 0 for j, s, e in x) + sum(e == 1 for j, s, e in y)
    return a, len(x)+len(y)-a


def parameters(pairs):
    """相邻半径对给出 2r = b + alpha (a-b)，取两条不同直线交点。"""
    ans = set()
    for (a, b), (c, d) in combinations(pairs, 2):
        slope = a-b-c+d
        if slope == 0:
            continue
        alpha = Fraction(d-b, slope)
        r = (b + alpha*(a-b)) / 2
        if 0 < alpha <= Fraction(1, 2) and 1 < r < 2 and r != Fraction(3, 2):
            ans.add((r, alpha))
    return sorted(ans)


def row(x, y, w, side, flip):
    """给一对相邻状态建立覆盖方程，每项为（平移增量，原型类别）。"""
    terms = []
    for swap, state in enumerate((x, y)):
        for j, s, e in state:
            negative = side ^ j
            tau_minus = e ^ swap
            h = w-s if negative else s
            k = 4*(flip ^ swap) + 2*negative + tau_minus
            terms.append((h, k))
    return tuple(sorted(terms))


def augmented(terms):
    v = [0, 0, 0, 0, 1]
    for h, k in terms:
        v[k % 4] += pow(2, h, P)
    return tuple(v)


@lru_cache(None)
def extend(basis, new_rows):
    """模 P 的独立行基。达到四维时返回 None。"""
    basis = list(basis)
    for v in new_rows:
        for i, b in basis:
            if v[i]:
                v = tuple((a-v[i]*c) % P for a, c in zip(v, b))
        if not any(v):
            continue
        if len(basis) == 3:
            return None
        i = next(i for i, a in enumerate(v) if a)
        scale = pow(v[i], -1, P)
        basis.append((i, tuple(a*scale % P for a in v)))
    return tuple(basis)


def cycles(S, edges, r, alpha):
    """枚举不重复状态的有向圈，固定最小状态为首项。"""
    graph = defaultdict(list)
    for (a, b), data in edges.items():
        if b + alpha*(a-b) == 2*r:
            for i, j, eq in data:
                graph[i].append((j, eq))
    for initial in range(len(S)):
        def walk(path, basis):
            for j, eq in graph[path[-1]]:
                if j < initial or (j != initial and j in path):
                    continue
                new_basis = extend(basis, eq)
                if new_basis is None:
                    continue
                if j == initial:
                    yield tuple(S[i] for i in path)
                else:
                    yield from walk(path + [j], new_basis)
        yield from walk([initial], ())


def equations(cycle, w):
    return {row(x, y, w, side, flip)
            for x, y in zip(cycle, cycle[1:] + cycle[:1])
            for side, flip in product(BITS, repeat=2)}


def exact_cover(constraints):
    """选择若干变量为一，使每行恰好得到一。允许行内变量重复。"""
    incidence = defaultdict(int)
    invalid = set()
    for i, line in enumerate(constraints):
        for var, count in Counter(line).items():
            if count > 1:
                invalid.add(var)
            incidence[var] |= 1 << i
    options = [{incidence[v] for v in line if v not in invalid} for line in constraints]

    @lru_cache(None)
    def search(todo):
        if not todo:
            return True
        best = None
        for i, choices in enumerate(options):
            if not (todo >> i) & 1:
                continue
            valid = [m for m in choices if (todo & m) == m]
            if not valid:
                return False
            if best is None or len(valid) < len(best):
                best = valid
        return any(search(todo ^ m) for m in best)

    return search((1 << len(constraints)) - 1)


def origin(R):
    lines = []
    for i, j in [(0, 0), (1, 0), (0, 1)]:
        for eq in R:
            line = []
            for h, k in eq:
                a, b = (i-h, j) if k < 4 else (i, j-h)
                if min(a, b) >= 0:
                    line.append((a, b, k))
            lines.append(line)
    return exact_cover(lines)


def corner(R, w):
    lines = []
    for i, j in {(0, 0), (1, 0), (w-1, 0), (w, 0), (w, 1), (w, w-1), (w, w)}:
        for eq in R:
            line = []
            for h, k in eq:
                a, b = (i+h, j) if k < 4 else (i, j-h)
                if b >= 0 and a-b >= w:
                    line.append((a, b, k))
            lines.append(line)
    return exact_cover(lines)


def derivative(R):
    """在 X=-1 时检验 C(X)g(X)=1 的值和一阶导数能否同时成立。"""
    basis = []
    for eq in sorted(R):
        u, v = [0]*4, [0]*4
        for h, k in eq:
            u[k % 4] += (-1)**h
            v[k % 4] -= h*(-1)**h
        for raw in [u + [0]*4 + [1], v + u + [0]]:
            line = tuple(map(Fraction, raw))
            for i, b in basis:
                line = tuple(x-line[i]*y for x, y in zip(line, b))
            if not any(line[:-1]):
                if line[-1]:
                    return False
            else:
                i = next(i for i, x in enumerate(line) if x)
                basis.append((i, tuple(x/line[i] for x in line)))
    return True


def verify(kind, w):
    S = list(states(kind, w))
    edges = defaultdict(list)
    for (i, x), (j, y) in product(enumerate(S), repeat=2):
        eq = tuple(augmented(row(x, y, w, side, 0)) for side in BITS)
        edges[area_pair(x, y)].append((i, j, eq))
    pairs = parameters(edges)
    counts = [0]*4
    ratios = Counter()
    for r, alpha in pairs:
        if r == Fraction(5, 3):
            continue
        for cycle in cycles(S, edges, r, alpha):
            R = equations(cycle, w)
            counts[0] += 1
            ratios[r] += 1
            if not origin(R):
                continue
            counts[1] += 1
            if not corner(R, w):
                continue
            counts[2] += 1
            if not derivative(R):
                continue
            counts[3] += 1
            raise AssertionError((kind, w, r, alpha, cycle))
    print(kind, w, len(S), len(pairs), *counts, flush=True)
    print('  ' + ', '.join(f'{r} × {count}' for r, count in sorted(ratios.items())))
    extend.cache_clear()


if __name__ == '__main__':
    print('类 w 状态 参数 过秩 过原点 过顶点 过导数')
    for kind, w in [('A', 1), ('B', 1), ('C', 2), ('D', 3), ('D', 5), ('E', 3)]:
        verify(kind, w)
