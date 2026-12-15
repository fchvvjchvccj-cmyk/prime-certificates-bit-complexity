"""小参数穷举与独立反例复核，不推断素数渐近密度。"""
from itertools import combinations
from math import gcd, isqrt, prod
from fractions import Fraction as F
from collections import Counter
from race_lift_test import BAD, historical
from race_screen import (Row, smooth_count, decompose, pick, prime, path,
                         verify, rows, require, Reject, attempt)
from race_split import signed_order


def sieve():
    for y in (111, 1000, 8192):
        for g in (F(139,500), F(711,2500), F(1,2)):
            ref = sum(prime(r) and max(decompose(r-1))**g.denominator <= y**g.numerator
                      for r in range(y//2+1, y+1))
            require(smooth_count(y, g, y) == ref)
    # 精确求和核对筛分母各素数替换方向及奇偶项。
    for R in (1, 4, 30, 200):
        def denom(A):
            value = F(0)
            for d in range(1, R+1):
                f = decompose(d)
                if any(e > 1 for e in f.values()):
                    continue
                value += prod(F(1, p-1) if A % p == 0 else F(2, p-2) for p in f)
            return value
        ref = denom(2)
        for A in (2, 6, 10, 30, 210, 2310):
            require(denom(A) >= ref*prod(F(p-2,p-1) for p in decompose(A) if p > 2))
    print("短筛9组，截断分母24组")


def order():
    stats = Counter()
    for r in range(5, 1500, 2):
        if not prime(r):
            continue
        f = decompose(r-1)
        for x in (2, 3, *BAD):
            if not x % r:
                continue
            for lo, hi, target in ((2, 22, 1), (4, 38, 3), (6, 51, 1)):
                row = Row(5, r, 2*r, lo, hi, 50, target, 17)
                try:
                    D, d, chain = path(x % r, r, f, row)
                except Reject:
                    stats["拒绝"] += 1
                    continue
                h = (r-1)//D
                require(d == signed_order(pow(x, h, r), r)[0])
                require(prod(chain) >= target and h % prod(chain) == 0)
                require(max(chain) <= 17 and lo <= (D >> f[2]) <= hi)
                stats["通过"] += 1
                stats["偶半次"] += int(D % 4 == 0)
                stats["未满阶"] += int(2*d != D)
    print("真实投影", stats)


def greedy():
    # 取大标签阈值 7，两个大标签已越过下限。
    total = 0
    for i in range(1, 9):
        for pool in combinations((3, 5, 7, 11, 13, 17, 19, 71), i):
            for lo in (15, 23, 41):
                if prod(pool) < lo or any(x*y > 7*lo and max(x,y) < lo
                                         for x,y in combinations(pool, 2) if min(x,y) > 7):
                    continue
                m = pick(pool, lo, 7*lo)
                require(lo <= m <= 7*lo and prod(pool) % m == 0)
                total += 1
    # 去掉两大因子限制就能失败。降序也非一般子集积判定。
    for pool in ((17,19), (3,17,19)):
        try:
            pick(pool, 41, 287)
        except Reject:
            continue
        raise AssertionError(pool)
    require(41 <= 3*17 <= 287)
    print("合格子集", total, "去掉限制后反例2组")


def negative():
    historical()
    for n in BAD:
        for v in ("direct", "triple", "limit"):
            require(not verify(n, "", v) and not verify(n, "1"*512, v))
            require(attempt(n, version=v) is None)
    for g in (F(".2844"), F(".278"), F(".274")):
        bands = list(rows(2**1024, g, False))
        for row in bands:
            require(row.goal <= row.y and row.lower <= row.upper)
        print("名义位长2^1024", g, len(bands))


if __name__ == "__main__":
    sieve()
    order()
    greedy()
    negative()
