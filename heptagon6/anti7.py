"""Rank-five specialization for the antisymmetric case in 平移秩.md."""
from itertools import product

if not __debug__:
    raise RuntimeError('Enable assertions')


def seq(x, modulus):
    # The two coordinates form a basis of solutions of
    # y_{i-1} + y_i + x_i y_{i+1} = 0 before imposing periodicity.
    a, b = (1, 0), (0, 1)
    y = [b]
    for t in x:
        a, b = b, tuple(-(u + v) * pow(t, -1, modulus) % modulus
                        for u, v in zip(a, b))
        y.append(b)
    return y


def equation(x, modulus):
    y = seq(x[:4], modulus)
    k = y[3][0] + y[4][0]
    return ((k - 1) * y[4][1] - y[3][1]) % modulus


def check_point(x):
    y = seq(x, 7)
    assert all(t % 7 and 4 * t % 7 != 1 for t in x)
    assert y[6:] == [(1, 0), (0, 1)]
    assert x[4:] == ((y[3][0]+y[4][0]) % 7, (1-y[4][0]) % 7, y[4][1])
    f0 = equation(x, 49)
    f1 = equation((x[0]+7,) + x[1:], 49)
    assert f0 % 7 == f1 % 7 == 0 and f0 != f1
    print('x', x, 'derivative', (f1-f0)//7 % 7)
    return y


def possible(x, y, coeff):
    a = b = 0
    d = 1
    for i in range(7):
        a += d*y[i][0]
        b += d*y[i][1]
        for j, m in enumerate(coeff):
            d = d * pow(x[(i+j) % 7], m, 7) % 7
    assert d == 1
    return a % 7 == b % 7 == 0


def run():
    choices = [(0, a, b, c, -1-c, -1-b, -1-a)
               for a, b, c in product(range(6), repeat=3)]
    for x in [(1, 4, 1, 4, 4, 3, 5), (1, 5, 5, 5, 3, 6, 5)]:
        y = check_point(x)
        choices = [t for t in choices if possible(x, y, t)]
        print('remaining', [t[1:4] for t in choices])
    assert not choices


if __name__ == '__main__':
    run()
