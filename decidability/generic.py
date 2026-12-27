#!/usr/bin/env python3
"""Sound three-way tests for the problem with just n and k as inputs.

The large-integer branch uses the working proofs in 只用整数的密度一判据.md,
连续份数的显式区间.md, 大边数的无条件区间.md and 每条对角线的例外上界.md.
The Python implementation uses big integers. Its memory use is not the
logarithmic bound for the streaming version described in the proof.
"""
from __future__ import annotations

import argparse
import json
from dataclasses import asdict, dataclass
from math import gcd, isqrt
from typing import Iterable, Sequence

POWER = 2048
OFFSET = 100
MIN_A = (OFFSET + 2)**POWER
RING_MIN = 1 << 65536
PAIR_RULE = "双旋转区间定理（研究稿）"
RING_RULE = "薄环区间定理（研究稿）"
ALL_RULE = "大边数无条件区间定理（研究稿）"
MIX_RULE = "两种对称群的充分条件（研究稿）"
RATE_RULE = "隐含因子判据（研究稿）"


@dataclass(frozen=True)
class Result:
    answer: str
    rule: str
    divisor: int | None = None
    H: int | None = None
    factor_a: int | None = None
    factor_b: int | None = None
    factor_c: int | None = None
    tested_quotients: int | None = None


def primes(limit: int) -> list[int]:
    marks = bytearray([1]) * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if marks[p]:
            marks[p*p::p] = bytes((limit - p*p)//p + 1)
    return [j for j in range(2, limit + 1) if marks[j]]


def split_factor(x: int, candidates: Iterable[int]) -> int | None:
    """Try to witness two different prime factors using a small prime."""
    if x < 2:
        return None
    for p in candidates:
        if p < 2:
            raise ValueError("试除数至少为二")
        if x % p == 0:
            # x divides p**length precisely when p contains all primes of x.
            return p if pow(p, x.bit_length(), x) != 0 else None
    return None


def criterion(n: int, k: int, d: int, factors: Sequence[int]) -> Result | None:
    if d < 1 or n % d:
        return None
    a = n//d
    b = k - a
    if a < MIN_A or b < MIN_A or a == b:
        return None
    # The mixed theorem limits c = k - 2*a, so it extends past b = 4*a*a.
    def mixed_witness() -> Result | None:
        c = k-2*a
        if a >= RING_MIN and a % 2 and 2*a <= c <= 4*a*a:
            f = split_factor(c, factors)
            if f is not None:
                return Result("有解", MIX_RULE, d, factor_c=f)
        return None

    u, v = min(a, b), max(a, b)
    if u >= RING_MIN and v <= 4*u*u:
        if d == 1 and n >= RING_MIN**2:
            return Result("有解", ALL_RULE, d)
        rule, H = RING_RULE, None
    elif b > 4*a*a:
        return mixed_witness()
    elif b > a:
        H = OFFSET + (b + a - 1)//a
        if POWER * (H.bit_length() - 1) >= a.bit_length() or H**POWER > a:
            return None
        rule = PAIR_RULE
    else:
        return None
    # Neither line requires a prime-power test.
    if ((d == 2 and a % 2) or
            (d == 1 and (a % 2 == 0 or b % 2 == 0 or gcd(a, b) > 1))):
        return Result("有解", rule, d, H)
    first = split_factor(a, factors) if a == u or v % u else None
    second = split_factor(b, factors) if first is None and (b == u or v % u) else None
    if first is None and second is None:
        return mixed_witness()
    return Result("有解", rule, d, H, first, second)


def verify_witness(n: int, k: int, result: Result) -> bool:
    """Check the integer hypotheses without assuming either factor is prime."""
    if result.rule == RATE_RULE:
        return verify_rate(n, k, result)
    if (result.tested_quotients is not None or
            (result.rule != MIX_RULE and result.factor_c is not None)):
        return False
    d, f1, f2 = result.divisor, result.factor_a, result.factor_b
    if not (n >= 3 and k >= 1 and d and d >= 1 and n % d == 0):
        return False
    a, b = n//d, k - n//d
    if b < 1 or a == b or result.answer != "有解":
        return False
    h = result.H
    if result.rule == ALL_RULE:
        return (d == 1 and h is None and f1 is None and f2 is None
                and n >= 1 << 131072 and b >= 1 << 65536
                and 4*b*b >= n and b <= 4*n*n)
    if result.rule == MIX_RULE:
        c = k - 2*a
        f = result.factor_c
        return (a >= 1 << 65536 and a % 2 == 1 and 2*a <= c <= 4*a*a
                and h is None and f1 is None and f2 is None and f is not None
                and 1 < f < c and c % f == 0 and pow(f, c.bit_length(), c) != 0)
    if result.rule == RING_RULE:
        if h is not None or min(a,b) < 1 << 65536 or max(a,b) > 4*min(a,b)**2:
            return False
    elif result.rule == PAIR_RULE:
        if b <= a or h is None or not ((h - 101)*a < b <= (h - 100)*a):
            return False
        if 2048 * (h.bit_length()-1) >= a.bit_length() or h**2048 > a:
            return False
    else:
        return False
    ok = (n == 2*a and a % 2 == 1) or (
        n == a and ((a & b & 1) == 0 or gcd(a, b) != 1))
    for x, f in ((a, f1), (b, f2)):
        if f is None:
            continue
        if not 1 < f < x or x % f:
            return False
        # Remove the shared primes, squaring the gcd at each round.
        g = f
        rest = x
        while g > 1:
            rest //= g
            g = gcd(g*g, rest)
        if rest == 1:
            return False
        if x == min(a,b) or max(a,b) % min(a,b):
            ok = True
    return ok


def power_exception(n: int, k: int) -> bool:
    """Test (4). The only possible 2**j is the largest power below k."""
    if k < 4:
        return False
    t = 1 << ((k-1).bit_length()-1)
    a = (k-t) // (1 if k % 2 else 2)
    return a > 0 and n % a == 0 and 4*a <= k <= 4*a*a


def proved_composite(x: int) -> bool:
    """One-sided only. A probable prime is never evidence of compositeness."""
    if x < 4:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        if x % p == 0:
            return p < x
    return pow(2, x-1, x) != 1


def hidden_divisor(n: int, k: int) -> Result | None:
    """No need to find the partition parameter a or factor the input."""
    if n < 3 or k < 4*RING_MIN**2 or k > 4*n*n or not n & (n-1):
        return None
    if (n+k).bit_length()*k < n+k or 4*gcd(n,k)**2 >= k or power_exception(n,k):
        return None
    count = 0
    for r in range(1, (4*n-1)//k+1):
        if n % r == 0:
            if not proved_composite(n//r):
                return None
            count += 1
    return Result("有解", RATE_RULE, tested_quotients=count)


def verify_rate(n: int, k: int, result: Result) -> bool:
    if n < 3 or k < (1 << 131074) or 4*n*n < k or n.bit_count() < 2:
        return False
    if result != Result("有解", RATE_RULE, tested_quotients=result.tested_quotients):
        return False
    if k*(n+k).bit_length() < n+k or gcd(n,k) > isqrt((k-1)//4):
        return False
    width = 1 if k % 2 else 2
    # The interval [k/2, k) contains a single power of two.
    b = 1 << (((k+1)//2-1).bit_length())
    if (k-b) % width == 0:
        a = (k-b)//width
        if 4*a <= k and 4*a*a >= k and n % a == 0:
            return False
    count = 0
    r = 1
    while r*k < 4*n:
        x, remainder = divmod(n, r)
        if not remainder:
            count += 1
            if (gcd(x, 2*3*5*7*11*13*17*19*23*29*31) == 1 and
                    pow(2, x-1, x) == 1):
                return False
        r += 1
    return count == result.tested_quotients


def decide(n: int, k: int, extra_d: int | None = None) -> Result:
    if n < 3 or k < 1:
        raise ValueError("需要 n≥3 且 k≥1")
    if extra_d is not None and extra_d < 1:
        raise ValueError("候选 d 必须是正整数")
    if n == 4:
        return Result("有解", "正方形条带")
    if (2*n) % k == 0:
        return Result("有解", "半扇区")
    if k == 3:
        return Result("无解", "三等分判据")
    if k == 4:
        return Result("有解", "四等分定理")
    if n >= MIN_A and k > 2*MIN_A and k <= 2*n + 4*n*n:
        length = n.bit_length() + k.bit_length()
        factors = primes(length)
        if extra_d:
            result = criterion(n, k, extra_d, factors)
            if result and verify_witness(n, k, result):
                return result
        # All criteria have k <= 2*a+4*a*a. Use a lower bound for a.
        min_a = max(MIN_A, (isqrt(4*k+1)-1)//4)
        for d in range(1, min(length, n//min_a) + 1):
            result = criterion(n, k, d, factors)
            if result and verify_witness(n, k, result):
                return result
    return hidden_divisor(n, k) or Result("未判定", "没有通过本程序的充分条件")


def demo() -> tuple[int, int]:
    a = (210 << 14336) + 192
    return 11*a, 3*a + 1


def natural(value: str) -> int:
    if value.startswith(("0x", "0X")):
        return int(value, 16)
    if not value.isascii() or not value.isdecimal():
        raise argparse.ArgumentTypeError("请用十进制非负整数或 0x 前缀的十六进制数")
    result = 0
    for offset in range(0, len(value), 9):
        part = value[offset:offset+9]
        result = result * (10**len(part)) + int(part)
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description="正多边形全等等分的三值判据")
    parser.add_argument("n", nargs="?", type=natural, help="边数")
    parser.add_argument("k", nargs="?", type=natural, help="份数")
    parser.add_argument("--demo", action="store_true", help="运行文中互素的大整数例")
    parser.add_argument("--rate-demo", action="store_true", help="运行隐含因子判据示例")
    parser.add_argument("--try-d", type=natural, help="在默认搜索前额外测试一个 n 的因子")
    args = parser.parse_args()
    if args.rate_demo and not args.demo and args.n is None and args.k is None:
        n = 3**83000
        k = 2*n-2
    elif args.demo and not args.rate_demo and args.n is None and args.k is None:
        n, k = demo()
    elif args.n is not None and args.k is not None and not (args.demo or args.rate_demo):
        n, k = args.n, args.k
    else:
        parser.error("请给出 n 和 k，或单独使用 --demo 或 --rate-demo")
    try:
        if args.rate_demo:
            result = hidden_divisor(n, k)
            if result is None:
                raise ArithmeticError("示例未通过判据")
        else:
            result = decide(n, k, args.try_d)
    except ValueError as error:
        parser.error(str(error))
    data = {key: (hex(v) if isinstance(v, int) and v.bit_length() > 512 else v)
            for key, v in asdict(result).items() if v is not None}
    data.update(n_bits=n.bit_length(), k_bits=k.bit_length())
    if result.divisor or result.rule == RATE_RULE:
        data["verified_integer_conditions"] = verify_witness(n, k, result)
    print(json.dumps(data, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
