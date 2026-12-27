"""有限符号证书。用 python3 characters.py 运行，仅需标准库。"""
from collections import Counter
from math import isqrt

# 键为 (p,d)，第一个字符串表示 H，第二个表示 epsilon。
SHORT = {
(11, 3): ('01101202222', '.-...-...--'),
(11, 4): ('01120122022', '....---.---'),
(11, 7): ('01101220121', '.-.----.-..'),
(11, 8): ('01121022022', '..-.-------'),
(13, 4): ('0121012202221', '.-..---.-...-'),
(13, 5): ('0122101222021', '.-....-.-...-'),
(13, 8): ('0110112201211', '.-.-.---.---.'),
(13, 9): ('0111101210212', '...-.--..--.-'),
(13, 10): ('0112111021022', '..--.---...-.'),
(17, 5): ('01221012220212221', '.-....-.-..--...-'),
(17, 7): ('01102210220121122', '.--...-.-.---.---'),
(17, 8): ('01201112021012212', '.......--.-.-.-.-'),
(17, 11): ('01121021122022222', '..-...-.---....-.'),
(17, 14): ('01221222121022012', '.-.--..--..----.-'),
(19, 4): ('0121012202221112221', '.-..---.-..-..-...-'),
(19, 7): ('0122121012122202211', '.-.--...---.-...---'),
(23, 9): ('01201111201202111111221', '...........-.-.....-..-'),
(23, 11): ('01201111221012021122212', '.......-..--.-.-.-..-.-'),
(23, 14): ('01121012112122022211211', '..-.-.--.------..-.---.'),
(29, 11): ('01201112112012021211111122121', '......--.....-.---.....-.--.-'),
(31, 11): ('0122121212101212121222022121211', '.-.------...-------.-...-------'),
}


def check(p, d, H, eps, zeros=True):
    """直接核验递推、符号、和、零点对数。"""
    assert len(eps) == len(H) == p
    assert set(eps) <= {-1, 1} and set(H) <= {0, 1, 2}
    assert eps.count(-1) % 2 == 0 and sum(H) % 3 != 0
    if zeros:
        assert sum(H[i] == H[(i+d) % p] == 0 for i in range(p)) >= 2
    for i in range(p):
        assert (H[i] + eps[i-1]*H[i-1] + eps[(i-d+1) % p]*H[(i+1) % p]) % 3 == 0


def sign_table(p, d):
    """对所有 p >= 7 的奇素数的符号表。"""
    h = (d-2) % p
    if h == 0:
        neg, w = (0, 2, 3, 5), '110220' + '1'*(p-6)
    elif h == 1:
        neg, w = (0, 1, 3, 4), '110220' + '1'*(p-6)
    elif h == p-3 and p == 7:
        neg, w = (0, 1, 3, 4), '0110212'
    elif h == p-3:
        neg, w = (0, 1, 3, 7), '01102102' + '1'*(p-9) + '2'
    elif h == p-2:
        neg, w = (0, 2, 3, 5), '102201' + '2'*(p-6)
    elif h == p-1:
        neg, w = (0, 3), '1222' + '1'*(p-4)
    else:
        neg, w = (0, 3), '1102'+'1'*(h-2)+'20'+'1'*(p-h-4)
    return list(map(int, w)), [-1 if i in neg else 1 for i in range(p)]


def construction(p, d):
    """寻找一组符合正文公式的参数。每个结果另由 check 直接检查。"""
    if (p, d) in SHORT:
        H, eps = SHORT[p, d]
        return list(map(int, H)), [{'.': 1, '-': -1}[x] for x in eps], 'table'
    a = d-1
    for l in range(1, 9):
        Z = {-x % p for x in (0, d, l*a, d+l*a)}
        if len(Z) < 4 or any((j+c) % p in Z for j in Z for c in (1, 2)):
            continue
        U = set()
        for j in range(l):
            for k in (0, 1, a-1):
                for b in (0, d):
                    U ^= {(-j*a-k-b) % p}
        status = 'one'
        if (p-len(Z)-2*len(U-Z)) % 3 == 0:
            W = Z | U
            for t in range(1, p):
                if any((j+t) % p in W for j in W):
                    continue
                if any((j+t+c) % p in Z for j in Z for c in (-2, -1, 1, 2)):
                    continue
                Z |= {(j+t) % p for j in Z}
                U |= {(j+t) % p for j in U}
                status = 'two'
                break
            else:
                continue
        def z(i):
            return int(i % p in Z)
        def K(i):
            return -1 if i % p in U else 1
        H = [0 if z(i) else K(i) % 3 for i in range(p)]
        eps = []
        for j in range(p):
            left = K(j)*K(j+1)*(-1)**z(j+2)
            right = K(j+a)*K(j+d)*(-1)**(z(j+d-2)+z(j+a))
            if not z(j) and not z(j+d):
                assert left == right
            eps.append(left if not z(j) else right)
        if eps.count(-1) % 2:
            eps[next(j for j in Z if z(j+d))] *= -1
        return H, eps, status
    raise ValueError((p, d))


def main():
    if not __debug__:
        raise RuntimeError("需要开启 assert，请去掉 Python 的 -O 选项。")
    counts = Counter()
    for p in range(7, 134):
        if any(p % j == 0 for j in range(2, isqrt(p)+1)):
            continue
        for d in range(p):
            H, eps = sign_table(p, d)
            check(p, d, H, eps, zeros=d == 0)
            counts['parity'] += 1
            if 3 <= d <= p-3 and p != 7 and (p, d) not in ((11, 5), (11, 6)):
                H, eps, tag = construction(p, d)
                check(p, d, H, eps)
                counts[tag] += 1
    assert counts['table'] == len(SHORT)
    print("全部符号证书通过", dict(counts))


if __name__ == '__main__':
    main()
