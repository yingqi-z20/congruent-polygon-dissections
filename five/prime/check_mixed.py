"""Compare a line exact cover against the conserved-word classification.
Standard library only. Runs without any input from the angle subdivision.
"""
from collections import Counter
from functools import cache
from itertools import combinations
from math import gcd


def require(test, *msg):
    if not test:
        raise ValueError(msg)


def inverse(x):
    return x[::-1].swapcase()


def reduced(x):
    w = []
    for s in x:
        if w and w[-1] == s.swapcase():
            w.pop()
        else:
            w.append(s)
    return ''.join(w)


C = 'BabA'


@cache
def letter(i):
    if i in (0, 1):
        return 'ab'[i]
    if i < 0:
        return reduced(letter(i+1) + inverse(letter(i+2)))
    return reduced(inverse(letter(i-2)) + letter(i-1))


def covers(a, b, length):
    """All solutions inside [0,length), anchored at min L = 0.

    The 2*length rows are the two copies of the line. A vacant position
    covers both its rows. The last block of columns omits the vacancy at 0.
    """
    options = {}
    for k in range(b, length-a):
        options[k] = (2*k+1, 2*(k+a), 2*(k-b))
    for k in range(a, length-b):
        options[k+length] = (2*k, 2*(k-a)+1, 2*(k+b)+1)
    for k in range(1, length):
        options[k+2*length] = (2*k, 2*k+1)
    rows = [0]*(2*length)
    for j, col in options.items():
        for i in col:
            rows[i] |= 1<<j
    block, bits = {}, {}
    for j, col in options.items():
        block[j] = 0
        for i in col:
            block[j] |= rows[i]
        bits[j] = sum(1<<i for i in col)

    def go(free, avail, used):
        if not free:
            yield used & ((1 << (2*length))-1)
            return
        score = 5
        rest = free
        while rest:
            bit = rest & -rest
            choice = rows[bit.bit_length()-1] & avail
            if choice.bit_count() < score:
                best, score = choice, choice.bit_count()
                if score <= 1:
                    break
            rest -= bit
        while best:
            bit = best & -best
            j = bit.bit_length()-1
            yield from go(free ^ bits[j], avail & ~block[j], used | bit)
            best -= bit

    yield from go((1 << (2*length))-1, sum(1<<j for j in options), 0)


def paths(a, b, length):
    """Independently generate every cyclic step word up to rotation."""
    D = a+b
    for downs in combinations(range(D), a):
        s = 0
        positions = []
        for i in range(D):
            positions.append(s)
            s += -b if i in downs else a
            if s < 0 or s+2*D >= length:
                break
        else:
            require(s == 0 and len(set(positions)) == D)
            p, m = [], []
            for i in range(D):
                j = (i+1) % D
                p.append(positions[i] + (0 if i in downs else 2*D))
                m.append(positions[j] + (2*D if i in downs else 0))
            yield sum(1<<i for i in p) | sum(1<<(i+length) for i in m)


@cache
def layer(indices):
    """Read an individual t-layer. A simultaneous index shift fixes C."""
    word = reduced(''.join(letter(2*j) for j in indices))
    r = len(word)//4
    require(word == inverse(C)*r, indices, word)
    require(3 <= len(indices) <= 3*r and len(indices)%3 == 0)
    require(len(set(Counter(j%3 for j in indices).values())) == 1)
    require(len({j%3 for j in indices}) == 3)
    if r == 2:
        if len(indices)==3:
            require(indices[1]-indices[0] == indices[2]-indices[1] == 2)
        else:
            for i in (0,3):
                require(indices[i+2]-indices[i] == 2)
    return r


def check(a, b, length, code):
    D = a+b
    P = {i for i in range(length) if code >> i & 1}
    M = {i for i in range(length) if code >> (i+length) & 1}
    L = M | {i+s for i in P for s in (a, -b)}
    require(L == P | {i-s for i in M for s in (a, -b)})
    require(len(L) == 3*len(P) == 3*len(M) and min(L) == 0 and max(L) < length)
    for U in (P,M):
        x = Counter(i%6 for i in U)
        require(x[0]-x[3] == x[2]-x[5] == x[4]-x[1], a,b,U)
    values = {layer(tuple(j//D for j in range(i,length,D) if j in L)) for i in range(D)}
    require(len(values) == 1, a,b,L)
    r, = values
    require(r == 1 or max(L) >= 6*D-a-1)
    require(r <= 2 or max(L) >= 8*D-1)
    if r == 1:
        require({2*D,max(L)-2*D}.issubset(P & M))
    if r <= 2:
        require(max(L)-2*D in M and 2*D in P)
    return r


def equality(a,b):
    D, length = a+b,6*(a+b)-a
    code = 0
    for j in range(D):
        z = (j+a)%D
        pp,mm = (((2,5),(0,3)) if j < b-a else
                 ((),(0,2,4)) if j < b else ((0,2,4),()))
        code |= sum(1<<(j+i*D) for i in pp)
        code |= sum(1<<(length+z+i*D) for i in mm)
    return code


def main():
    for i in range(-24,25):
        require(letter(i+6) == reduced(C+letter(i)+inverse(C)))
        require(reduced(letter(i)+letter(i+2)+letter(i+4)) == inverse(C))
    print('a b length covers r1 r2 r3 other')
    for a,b,limit in [(1,7,8),(5,11,6),(1,13,8),(7,13,0),(1,19,0),(5,17,0)]:
        require(gcd(a,b) == 1 and (a-b)%6 == 0)
        D = a+b
        threshold = 6*D-a-1
        for length in [threshold,threshold+1] + ([limit*D] if limit else []):
            expected = set(paths(a,b,length))
            hist = Counter()
            sharp = False
            for sol in covers(a,b,length):
                r = check(a,b,length,sol)
                hist[r] += 1
                if r == 1:
                    expected.remove(sol)
                elif length == threshold+1 and sol == equality(a,b):
                    sharp = True
            require(not expected and hist[1] > 0)
            require(length != threshold+1 or (sharp and hist[2] == 1), 'missing equality example', a,b)
            print(a,b,length,sum(hist.values()),hist[1],hist[2],hist[3],
                  sum(v for r,v in hist.items() if r > 3),flush=True)

if __name__ == '__main__':
    main()
