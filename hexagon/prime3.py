"""正六边形的三平行四边形模型。生成全部方向表，或独立核验截线证书。

仅需标准库。推导和命令见 prime3.zh.md。程序中的长度顺序依次是
a_A,b_A,a_B,b_B,a_C,b_C。对同一张投影，把各对交换就是另一族截线。
"""
import argparse
import ast
import functools
import itertools
import math
import pathlib
import sys

CERT = pathlib.Path(__file__).with_name("prime3-certificate.tsv")
DEFAULT = (5, 7, 11, 13)


def partitions(n, k):
    if k == 1:
        yield (n,)
    else:
        for a in range(n + 1):
            for tail in partitions(n - a, k - 1):
                yield (a,) + tail


def kernel(row):
    # 与 row 和 (1,1,1) 同时正交，首个非零分量取负。
    x = tuple(row[(i+1) % 3] - row[(i+2) % 3] for i in range(3))
    g = math.gcd(*x)
    if not g:
        raise ValueError("本程序只枚举大于 3 的素数")
    x = tuple(t // g for t in x)
    return min(x, tuple(-t for t in x))


def swap(row):
    return tuple(row[j ^ 1] for j in range(6))


def arrangements(p):
    """按任意输入、输出方向重标号去重。保留所有秩二计数表。"""
    seen = set()
    for t in partitions(p, 6):
        # 三个平移 i -> h+i 和三个反射 i -> h-i（模 3）。
        C = [tuple(t[(f-i) % 3] + t[3+(f+i) % 3] for i in range(3))
             for f in range(3)]
        w = kernel(C[0])
        if any(sum(a*b for a, b in zip(w, r)) for r in C):
            continue
        v = kernel([r[0] for r in C])
        if tuple(sorted(w)) != w or tuple(sorted(v)) != v:
            continue
        # 不重复时把可能的 0 核坐标挪到第三位。
        orders = [(0, 2, 1) if w[1] == 0 else (0, 1, 2)]
        # 两块同类型时，未用类型对应核向量的严格极值。
        orders.extend((i, i, 3-i-h) for h in (0, 2) for i in range(3) if i != h)
        for order in orders:
            boards = []
            for f in range(3):
                n = tuple(x for i in order
                          for x in (t[(f-i) % 3], t[3+(f+i) % 3]))
                boards.append(min(n, swap(n)))
            boards = tuple(sorted(boards))
            if boards in seen:
                continue
            seen.add(boards)
            yield int(order[0] == order[1]), tuple(w[j] for j in order), boards


@functools.lru_cache(None)
def cases(p):
    return list(arrangements(p))


def layer_counts(p, i):
    return [n for r in cases(p)[i][2] for n in (r, swap(r))]


def rows(x, n):
    """给定正整数单位的六边长和外框边长，枚举所有可能的截线计数。"""
    def go(j, left, r):
        if j == 6:
            if left == 0:
                yield r
            return
        for a in range(min(n[j], left // x[j]) + 1):
            yield from go(j+1, left-a*x[j], r+(a,))
    return list(go(0, x[6], ()))


def covered_and_spanned(p, x, n, lines):
    # 每一件都要出现在某条截线上。
    if any(k and not any(r[j] for r in lines) for j, k in enumerate(n)):
        return False
    # 在 F_p 上把增广截线向量消元，校验高度加权和。
    basis = {}

    def reduce_row(r):
        for j in range(7):
            if r[j] % p == 0:
                continue
            if j not in basis:
                basis[j] = tuple((v*pow(r[j], -1, p)) % p for v in r)
                return False
            r = tuple((u - r[j]*v) % p for u, v in zip(r, basis[j]))
        return True

    for r in lines:
        reduce_row(r + (1,))
    target = tuple(n[j] * x[j ^ 1] for j in range(6)) + (0,)
    return reduce_row(target)


def discrepancy(x, n, r, c):
    # 真铺法中，所有这些值按截线所在高度的长度取平均，结果必为零。
    return sum(c[j] * (r[j]*x[6] - n[j]*x[j ^ 1]) for j in range(6))


def find_witness(x, samples):
    for size in range(1, 4):
        for c in itertools.product(range(-size, size+1), repeat=6):
            if max(map(abs, c)) != size:
                continue
            for f, (n, lines) in enumerate(samples):
                if all(discrepancy(x, n, r, c) > 0 for r in lines):
                    return f, c
    raise ValueError(f"未找到分离不等式，请另行检查边长 {x}")


def dimensions(line):
    # C++ 输出仅作数据解析，最终不等式在 Python 中重验。
    key, place, residue, values = line.split()
    if key != "solution":
        raise ValueError(line)
    p, i = map(int, place.split(","))
    x = tuple(ast.literal_eval(values))
    if len(x) != 7 or any(type(t) is not int or not 0 < t <= x[6] for t in x):
        raise ValueError(line)
    if math.gcd(*x) != 1 or x[6] % p:
        raise ValueError(line)
    if any(x[j]+x[j+1] > x[6] for j in (0, 2, 4)):
        return None
    return p, i, x


def make_certificate():
    seen = set()
    for line in sys.stdin:
        case = dimensions(line)
        if case is None or case in seen:
            continue
        seen.add(case)
        p, i, x = case
        samples = []
        for n in layer_counts(p, i):
            lines = rows(x, n)
            if not covered_and_spanned(p, x, n, lines):
                break
            samples.append((n, lines))
        else:
            f, c = find_witness(x, samples)
            yield (p, i, *x, f, *c)


def verify(records):
    answer = {}
    for entry in records:
        if len(entry) != 16:
            raise ValueError(entry)
        p, i = entry[:2]
        x, f, c = entry[2:9], entry[9], entry[10:]
        sig = (p, i, x)
        if sig in answer or not 0 <= f < 6 or min(x) <= 0:
            raise ValueError(entry)
        if math.gcd(*x) != 1 or x[6] % p:
            raise ValueError(entry)
        if any(x[j]+x[j+1] > x[6] for j in (0, 2, 4)):
            raise ValueError(entry)
        if p*sum(x[j]*x[j ^ 1] for j in (0, 2, 4)) != 3*x[6]**2:
            raise ValueError(entry)
        for k, n in enumerate(layer_counts(p, i)):
            if sum(n[j]*x[j]*x[j ^ 1] for j in range(6)) != x[6]**2:
                raise ValueError(entry)
            lines = rows(x, n)
            if not covered_and_spanned(p, x, n, lines):
                raise ValueError(entry)
            if k == f:
                answer[sig] = min(discrepancy(x, n, r, c) for r in lines)
                if answer[sig] <= 0:
                    raise ValueError(entry)
    return answer


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    flags = parser.add_mutually_exclusive_group()
    flags.add_argument("--generate", action="store_true", help="为 C++ 枚举程序生成方向表")
    flags.add_argument("--certify", action="store_true", help="把 C++ 标准输出转换成证书")
    parser.add_argument("--file", type=pathlib.Path, default=CERT, help="要核验的证书路径")
    parser.add_argument("primes", type=int, nargs="*", help="指定素数，默认 5 7 11 13")
    opt = parser.parse_args()
    ps = opt.primes or DEFAULT
    if any(p < 5 or p > 19 or p % 2 == 0 or p % 3 == 0 for p in ps):
        raise ValueError("仅支持 5、7、11、13、17、19")
    if opt.generate:
        for p in ps:
            for i, (dup, w, boards) in enumerate(cases(p)):
                print(p, i, dup, *w, *itertools.chain(*boards))
    elif opt.certify:
        records = sorted(make_certificate())
        verify(records)
        for record in records:
            print(*record, sep="\t")
    else:
        records = [tuple(map(int, s.split())) for s in opt.file.read_text().splitlines()
                   if s.strip()]
        answer = verify(records)
        for p in ps:
            vals = [v for (q, i, x), v in answer.items() if p == q]
            print(f"p={p}  方向表 {len(cases(p))}  截线反证 {len(vals)}  "
                  f"最小严格差值 {min(vals) if vals else '无候选'}")
        print("证书中的每组不等式均已通过。候选名单的完备性需重跑 C++ 枚举。")


if __name__ == "__main__":
    main()
