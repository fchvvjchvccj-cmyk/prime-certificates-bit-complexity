"""短字路径回归。只计数学算法的模乘数，双栈收费由 Lean 的前提给出。"""

import subprocess
from math import gcd, isqrt, prod
from random import Random


def width(n):
    return 1 + 3 * n.bit_length() // 8


def factors(t):
    # 仅用于有限回归，通用定理量化所有已经认证的素因子表。
    out = subprocess.check_output(["factor", str(t)], text=True, timeout=15)
    values = list(map(int, out.split(":")[1].split()))
    assert prod(values) == t
    return values


def calls(e):
    return e.bit_length() + e.bit_count() - 2


def strip(n, a, primes):
    f = c = 1
    rest = prod(primes)
    for q in primes:
        rest //= q
        y = pow(a, f * rest, n)
        if y != 1:
            f *= q
            c = (c * (y - 1)) % n
    return f, c


def solve(n, x, known, primes):
    if x == 1:
        return 1, 1, 0
    if len(primes) == 1:
        q = primes[0]
        assert known or pow(x, q, n) == 1
        return q, x - 1, 0 if known else calls(q)
    mid = len(primes) // 2
    right = prod(primes[mid:])
    l, lc, lt = solve(n, pow(x, right, n), known, primes[:mid])
    r, rc, rt = solve(n, pow(x, l, n), True, primes[mid:])
    return l * r, lc * rc % n, calls(right) + lt + calls(l) + rt


def compare(n, a, order, primes):
    assert pow(a, n - 1, n) == 1
    assert prod(primes) == n - 1
    rng = Random(20261212)
    costs = []
    for i in range(18):
        if i == 1:
            primes.reverse()
        elif i > 1:
            rng.shuffle(primes)
        f, c = strip(n, a, primes)
        e, d, t = solve(n, a, False, primes)
        assert f == e == order and e ** 3 <= n
        assert gcd(n, c) > 1 and gcd(n, d) > 1
        assert len(primes) <= 2 * t
        costs.append(t)
    print("位数、实际阶、表长、共享幂模乘最小和最大值", n.bit_length(), order,
          len(primes), min(costs), max(costs), flush=True)


def alternating(n):
    return n >= 21 and n.bit_length() % 2 == 1 and 3 * n + 1 == 1 << (n.bit_length() + 1)


def main():
    for k in range(1, 11):
        for d in range(k + 1):
            assert sum(i >> (k - d) == 0 for i in range(1 << k)) == 1 << (k - d)
    for n in range(1, 65536, 2):
        s = bin(n)[2:]
        assert alternating(n) == (len(s) >= 5 and s == "10" * (len(s) // 2) + "1")
        if alternating(n):
            assert any(n % q == 0 for q in range(2, isqrt(n) + 1))
    for a in (20, 110, 560, 2 * (9 * ((1 << 20) + 1) + 1)):
        n = a ** 3 - 1
        assert a % 9 == 2 and n % 8 == 7
        assert a <= 1 << width(n)
        assert pow(a, (n - 1) // 3, n) == a ** 2
        assert gcd(n, a ** 2 - 1) == a - 1
        compare(n, a, 3, factors(n - 1))
    for j in (6, 8, 10, 16, 24, 48, 96):
        x = 1 << j
        a = (2 * x + 1) * x ** 3
        n = (a ** 2 + 1) * (a ** 3 + 1)
        f = (n - 1) & (1 - n)
        p, r = divmod((n - 1) // f - 1, f)
        delta = (r + 1) ** 2 - 4 * p
        assert f == x ** 6 and 0 < delta and delta % 3 == 2
        assert pow(a, n - 1, n) == 1
        assert pow(a, 12, n) == 1 and all(pow(a, q, n) != 1 for q in (4, 6))
        assert n.bit_length() >= 24 * 5 and a - 1 < 1 << (width(n) - 5)
        if j <= 10:
            compare(n, a, 12, 2 * factors(a) + factors(a ** 3 + a + 1))
    for p in (17, 19, 31, 61, 127, 257):
        n = (4 ** p - 1) // 3
        a = 1 << width(n)
        assert alternating(n) and n % 16 == 5
        assert a < n and pow(a, n - 1, n) == 1 and pow(a, 2 * p, n) == 1
        assert (2 * p) ** 3 < n
    print("短字、轮筛、阶与共享树回归通过")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("复核需要启用断言")
    main()
