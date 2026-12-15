"""复查短字编码、素合数对照、间距族与首尾编码的漏筛样例。"""
from math import gcd, isqrt, prod


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def width(n):
    return 1 + 3 * n.bit_length() // 8


def encode(w, i):
    r, t = divmod(i, 8)
    return ((1 + t // 3) << (w - 1)) + 4 * r + 1 + t % 3


def decode(w, a):
    top, middle = divmod(a, 1 << (w - 1))
    r, tail = divmod(middle, 4)
    assert 1 <= top <= 3 and 1 <= tail <= 3
    i = 8 * r + 3 * (top - 1) + tail - 1
    assert i < 1 << w and encode(w, i) == a
    return i


def audit_words():
    for w in range(3, 15):
        words = range(1 << w)
        for i in words:
            a = encode(w, i)
            assert 1 << (w - 1) <= a < 1 << (w + 1) and a % 4
            assert decode(w, a) == i
        for d in range(w + 1):
            gone = [i for i in words if "10" not in f"{i:0{w}b}"[:d]]
            assert len(gone) == (d + 1) << (w - d)
            assert set((1 << j) - 1 for j in range(w + 1)) <= set(gone)
    print("已穷举 3 至 14 位编码和全部前缀长度")


def ordinary():
    # 素数只测大阶条件。合数只统计主幂通过，二者都不冒充完整核验。
    for flag in (True, False):
        seen = tested = ok = 0
        for n in range(4097, 8192, 2):
            if prime(n) != flag:
                continue
            seen += 1
            w = width(n)
            for i in range(1 << w):
                a = encode(w, i)
                tested += 1
                if pow(a, n - 1, n) != 1:
                    continue
                if flag:
                    t = 1
                    while t**3 <= n and pow(a, t, n) != 1:
                        t += 1
                    ok += t**3 > n
                else:
                    ok += 1
        print("素数大阶" if flag else "合数主幂", seen, ok, tested)


def sample(base, p, wheel):
    x = base**8
    n = (x**p - 1) // (x - 1)
    if gcd(wheel, n) != 1 or (n - 1) % (8 * p):
        return False
    b = n.bit_length()
    f = (n - 1) & (1 - n)
    u = (n - 1) // f
    q, r = divmod(u - 1, f)
    assert n % 8 == 1 and u > 1 and (r + 1)**2 < 4 * q
    assert n % ((base**(4*p) - 1) // (base**4 - 1)) == 0
    w = width(n)
    if base == 2:
        j = w
        i = (1 << w) - 1
    elif base == 6:
        j = next(t for t in (3*p-3, 3*p-4) if "10" in f"{6**t-1:0{w}b}"[:7])
        i = 6**j - 1
    else:
        assert (p - 1) % f == 0
        j = 3*p - 3
        j += 3**j < 1 << (w - 1)
        i = decode(w, 3**j)
    a = base**j
    assert 0 <= i < 1 << w and 1 < a < n
    assert (encode(w, i) if base == 3 else 1 + i) == a
    e = 8*p // gcd(8*p, j)
    assert p <= e and e**3 <= n and pow(a, e, n) == 1
    assert all(pow(a, e // t, n) != 1 for t in (2, p) if e % t == 0)
    assert pow(a, n - 1, n) == 1
    print("底数基、素指数、位数、字宽、底数指数、自动因子、实际阶", base, p, b, w, j, f, e)
    return True


if __name__ == "__main__":
    audit_words()
    ordinary()
    wheel = prod(t for t in range(2, 98) if prime(t))
    for base in (2, 6, 3):
        found = 0
        for p in range(17, 400):
            if prime(p) and sample(base, p, wheel):
                found += 1
                if found == 3:
                    break
        assert found == 3
