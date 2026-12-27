"""Check the 35th-root Fourier minors in the six-copy argument. Python 3.8+."""
from itertools import combinations

P, W = 71, 2
E = (0, 1, -1, 24, -24, 23, -23)


def full_rank(indices):
    rows = [[pow(W, (i * e) % 35, P) for e in E] for i in indices]
    for j in range(7):
        h = next((i for i in range(j, 7) if rows[i][j]), None)
        if h is None:
            return False
        rows[h], rows[j] = rows[j], rows[h]
        inv = pow(rows[j][j], -1, P)
        for i in range(j + 1, 7):
            r = rows[i][j] * inv
            rows[i] = [(x - r * y) % P for x, y in zip(rows[i], rows[j])]
    return True


def verify():
    if pow(W, 35, P) != 1 or pow(W, 5, P) == 1 or pow(W, 7, P) == 1:
        raise ValueError("unexpected root order")
    count = 0
    for k in range(1, 5):
        indices = tuple(range(0, 35, 5)) + tuple(range(k, 35, 5))
        for selected in combinations(indices, 7):
            if not full_rank(selected):
                raise ValueError((k, selected))
            count += 1
    print("Full rank over F_71 for", count, "minors")


if __name__ == "__main__":
    verify()
