"""短字标记、取三幂及早退的交叉检查。大数用一个已核实素因子见证不等。"""

from collections import Counter
from math import gcd, isqrt


def mark(w, r, i):
    assert 0 <= i < 1 << w and 0 <= r < 8
    x = 8 * (8 * ((1 << w) + i) + r) + 3
    assert x % 64 // 8 == r and x.bit_length() == w + 7
    return x


def factors(n):
    v, t = n - 1, 1
    while v % 9 == 0:
        t *= 3
        v //= 9
    assert v * t * t == n - 1
    return t, v


def classify(n, x, inv, t, v):
    a = x * inv % n
    if a**12 * x % n == x % n:
        return "低阶退出"
    if v >= t:
        return "取因子退出"
    y = pow(a, v * t, n)
    if y == 1:
        return "首投影退出"
    return "通过" if pow(y, t, n) == 1 else "末回验退出"


def small():
    rows = Counter()
    for n in range(5, 3000, 2):
        prime = all(n % p for p in range(2, isqrt(n) + 1))
        kind = "素数" if prime else "合数"
        t, v = factors(n)
        inv = pow(1 << 16, -1, n)
        for r in range(8):
            for i in range(4):
                x = mark(2, r, i)
                a = x * inv % n
                stage = classify(n, x, inv, t, v)
                rows[kind, stage] += 1
                # 用直接总幂核查分段计算，包含底数非单位的输入。
                accept = (x * pow(a, 12, n) % n != x % n and v < t
                          and pow(a, v * t, n) != 1 and pow(a, n - 1, n) == 1)
                assert (stage == "通过") == accept
                assert not accept or prime
                if prime:
                    assert stage != "末回验退出"
    print("小模数回归", sorted(rows.items()))


def large():
    n = 2 * 3**82870 + 1
    t, v = factors(n)
    b = n.bit_length()
    p = next(j for j in range(3, 65537, 2) if n % j == 0)
    assert all(p % j for j in range(2, isqrt(p) + 1))
    assert t == 3**41435 and v == 2 and 1 < p < n
    radix = 1 << (16384 * ((b + 16385) // 16384))
    assert radix >= 4 * n and gcd(n, radix) == 1
    inv = pow(radix, -1, p)
    print("大样例位长与首因子", b, p)
    for w in (2, 970, 1011, 1014, 1 + 3*b//8 - 3):
        found = []
        for r in range(8):
            for i in range(min(64, 1 << w)):
                x = mark(w, r, i)
                a = x * inv % p
                if gcd(x, n) != 1 or pow(a, 12, p) == 1:
                    continue
                if pow(a, 2 * (n - 1), p) == 1:
                    continue
                y = pow(a, v*t, p)
                assert y != 1 and pow(y, t, p) != 1
                found.append(i)
                break
        print("自由位数、命中类数和各类首个字", w, len(found), found)
        assert len(found) == 8


if __name__ == "__main__":
    small()
    large()
