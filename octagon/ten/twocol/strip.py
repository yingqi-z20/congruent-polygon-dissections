"""核对相邻两行的截面方程。仅使用 Python 标准库。"""
from itertools import product


def bit(x, j):
    return (x >> j) & 1


def weight(x, j):
    return bit(x, j-1) + 2*bit(x, j) + bit(x, j+1)


def valid(a, b, c):
    if b & (a | c):
        return False
    return all(weight(a, j) + 2*weight(b, j) + weight(c, j) - bit(b, j) == 3
               for j in (1, 2))


def verify():
    if not __debug__:
        raise RuntimeError("请保留断言")
    triples = {t for t in product(range(16), repeat=3) if valid(*t)}
    words = triples
    sizes = [len(words)]
    for _ in range(2):
        words = {w+(k,) for w in words for k in range(16) if w[-2:]+(k,) in triples}
        sizes.append(len(words))
    expected = {
        tuple(sum((1 << j) for j in range(4) if (a+(j-1)*d-k) % 5 == 0)
              for k in range(-2, 3))
        for a in range(5) for d in (-2, 2)
    }
    assert sizes == [24, 15, 10] and words == expected
    print("admissible blocks of width 3, 4, 5", *sizes)
    for w in sorted(words):
        print("".join(format(x, "x") for x in w),
              *(next(k-2 for k in range(5) if bit(w[k], j)) for j in range(4)))


if __name__ == "__main__":
    verify()
