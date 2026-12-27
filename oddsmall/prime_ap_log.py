"""逐角带核对定理 35 的日志覆盖。只检查记录的完整性，不能替代实际重算。"""

from collections import defaultdict
from math import gcd
from pathlib import Path
import re
import sys


def check(path, n):
    expected = {(h, a, b, k) for h in range(9, 3*n, 3)
                for b in range(1+(h % 6 == 0)) for a in range(1, (h+1)//2)
                if gcd(a, h) == 1 for k in range(16)}
    total = defaultdict(lambda: [0, 0, 0])
    for row in Path(path).read_text().splitlines():
        match = re.fullmatch(r'n=(\d+) h=(\d+) step=(\d+) beta=(\d+) v=(\d+)/16'
                             r' boxes=(\d+) certificates=(\d+)((?: \d+:\d+/\d+)+)', row)
        if match is None:
            raise ValueError(row)
        p, h, a, b, k, boxes, certs = map(int, match.groups()[:7])
        counts = re.findall(r'(\d+):(\d+)/(\d+)', match.group(8))
        if (p != n or boxes <= 0 or certs <= 0 or
                any(int(j) > int(l) for _, j, l in counts) or
                sum(int(j) for _, j, _ in counts) != certs):
            raise ValueError(row)
        expected.remove((h, a, b, k))
        group = total[h, b]
        group[0] += 1
        group[1] += boxes
        group[2] += certs
    if expected:
        raise ValueError(sorted(expected))
    print('h beta bands boxes certificates')
    for key in sorted(total):
        print(*key, *total[key])
    print('all', *map(sum, zip(*total.values())))


if __name__ == '__main__':
    check(sys.argv[1] if len(sys.argv) > 1 else 'certificates/prime_ap11.log',
          int(sys.argv[2]) if len(sys.argv) > 2 else 11)
