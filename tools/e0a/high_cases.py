"""独立复核双模筛边界样例的候选表，用小合数对照完整分解。"""
from math import gcd, prod


def factors(x):
    """返回不同的素因子，输入仅限小整数和已经约小的最大公因数。"""
    assert x > 0
    p = 2
    while p * p <= x:
        if x % p == 0:
            yield p
            while x % p == 0:
                x //= p
        p += 1 if p == 2 else 2
    if x > 1:
        yield x


def options(n, p, d):
    m = p ** (2 * d) - 1
    return set(factors(gcd(pow(n, 2 * d, m) - 1, m)))


def orbit(n, h, d):
    return {pow(n, i, h) for i in range(2 * d)}


def points(n, h, d):
    k = h.bit_length() - 1
    return 2 * k + int(3 << k <= 2 * h) if pow(n, d, h) == 1 else k


def small_checks():
    count = 0
    for n in range(3, 200):
        ps = list(factors(n))
        if ps == [n]:
            continue
        for d in (1, 2):
            direct = set()
            for h in factors(n ** (2 * d) - 1):
                roots = orbit(n, h, d)
                by_orbit = all(p % h in roots for p in ps)
                by_order = all(pow(p, len(roots), h) == 1 for p in ps)
                assert by_order == by_orbit
                if by_orbit:
                    direct.add(h)
            for p in ps:
                allowed = {h for h in options(n, p, d) if p % h in orbit(n, h, d)}
                assert direct <= allowed
                count += 1
    return count


def boundary(b, p, index, expected, extra):
    n = (1 << b) - 1
    assert list(factors(b)) == [b] and list(factors(p)) == [p]
    assert n % p == 0 and p == 2 * index * b + 1
    assert all(pow(2, b, 2 * i * b + 1) != 1 for i in range(1, index))
    if b == 150827:
        x = 1 << 5801
        a = (x**13 - 1) // ((x - 1) * 8191)
        c = (x**13 + 1) // ((x + 1) * 2731 * 150827 * 2004175889)
        blocks = [a, c, (n - 1) // (a * c)]
        limit, k = 139199, 8
    else:
        x, m = 1 << 12433, 13 * 249903301
        blocks = [(x**4 - x**2 + 1) // m, 6*m*(x**2 - 1), x**2 + 1,
                  x**2 + x + 1, (x**2 - x + 1) // 3]
        limit, k = 99401, 10
    assert prod(blocks) == n - 1
    assert all(gcd(z, (n-1) // z) == 1 for z in blocks)
    assert max(blocks)**2 < 1 << limit
    print(b, "互素块位长", [z.bit_length() for z in blocks])
    for d, low in enumerate(expected, 1):
        pool = options(n, p, d)
        allowed = {h for h in pool if p % h in orbit(n, h, d)}
        proved = {2, b} | {h for h in allowed if len(orbit(n, h, d)) == h - 1}
        assert proved <= allowed
        h, gap = extra.get(d, (0, 0))
        assert allowed - proved == ({h} if h else set())
        assert sum(points(n, h, d) for h in proved) == low
        assert sum(points(n, h, d) for h in allowed) == low + gap
        m = p ** (2 * d) - 1
        assert prod(pool)**k % gcd(pow(n, 2 * d, m) - 1, m) == 0
        print(d, sorted(allowed), low, low + gap)


if __name__ == "__main__":
    print("小合数逐因子核对次数", small_checks())
    boundary(150827, 25640591, 85, [36, 38, 38, 40, 39, 46, 36, 44, 38, 44, 40, 52],
             {9: (3061, 11)})
    boundary(149197, 49831799, 167, [36, 36, 36, 36, 39, 36, 36, 40, 40, 42, 40, 36],
             {6: (37, 5), 12: (37, 10)})
