"""独立复算双步预演、双轨因子筛、首次命中与证书时限。仅在云端执行。"""
from math import gcd, isqrt


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def deadline(b):
    total = 0
    while b > 64:
        q = b // 2 + 2
        total += b * (q - 1)
        b = q
    return total


def floor(b):
    return 2 * (4 * (2*b.bit_length() + 6) - b % 4) * b + 1


def lanes(b, k):
    """逐位模拟两个半模数的生成，检查偏移进位和列宽。"""
    base = k * b
    gap = 3 if b & 2 else 1
    targets = (4 * base - gap * b, 4 * base)
    w = 2 * b.bit_length() + 3
    for c, target in zip((gap, 0), targets):
        carry = 3
        result = 0
        for j in range(w):
            z = 4 * ((base >> j) & 1) + carry + 3 - c * ((b >> j) & 1)
            carry = z // 2
            assert 0 <= carry < 8
            result |= (z & 1) << j
        assert result == target and 2 * result < 1 << w
        assert carry == 3
    return targets


def spin(b, h):
    """用一条轨道验证两步串接和预演。两轨的减法选择互不依赖。"""
    d, r = 0, 0
    first = second = False
    while d+1 < b:
        assert first == (r >= h)
        r = 2*r - 2*h if first else 2*r+1
        assert second == (r >= h)
        r = 2*r - 2*h if second else 2*r+1
        assert 0 <= r <= 2*h
        d += 2
        first = r >= h
        second = (2*r+1 >= h, 2*r-2*h >= h)[first]
    if d < b:
        r = 2*r - 2*h if first else 2*r+1
    assert r == (pow(2, b, 2*h+1) - 1) % (2*h+1)
    return r == 0


def fee(b, j, fast):
    s = b.bit_length()
    w = 2*s+3
    count = 33*b+14*s-16*b.bit_count()+23
    reps = (b+1)//2 if fast else b
    limit = 2*s+5 if fast and b >= 8 else s+3
    return count + j*(reps+1)*(28*w+4) + (j == limit)*b + 7*w + 2


def inspect(b):
    s = b.bit_length()
    i = next((d for d in range(2, isqrt(b)+1) if b % d == 0), b)
    trips = i + sum(b // d for d in range(2, min(b, i+1))) - (i != b)
    initial = 11*b - 4*b.bit_count() + 11*s + 6 + trips*(16*s+4) + i
    hit, j, adv, marker = None, 0, True, s
    if i == b:
        limit = 2*s+5 if b >= 8 else s+3
        for j in range(1, limit+1):
            marker += adv
            adv = b < 8 or not adv
            assert (marker == 2*s+3) == (j == limit)
            x, y = lanes(b, j)
            a, c = spin(b, x), spin(b, y)
            if b >= 8 and (a or c):
                hit = 2*(x if a else y)+1
                break
        if 8 <= b <= 512:
            n = (1 << b) - 1
            first = next((q for q in range(2, floor(b)) if n % q == 0), None)
            assert first == hit
        if hit:
            assert hit < (1 << b) - 1 and pow(2, b, hit) == 1
    old = fee(b, min(j, s+3), False) if j else 0
    new = fee(b, j, True) if j else 0
    if b >= 131072:
        assert 4*(initial+new+3) <= b*b and (not j or new < old)
    return j, hit, old, new, initial+new


def main():
    for b in range(2, 513):
        inspect(b)
        # 偶数终点也在独立测试中执行，不依赖位长试除的提前退出。
        spin(b, b)
    for e in range(17, 257):
        for b in [1 << e, (1 << (e+1))-1]:
            s = b.bit_length()
            assert fee(b, 2*s+5, True) < fee(b, s+3, False)
    for b in [131072, 131073, 147503, 147709, 150827, 149197, 220729]:
        j, hit, old, new, total = inspect(b)
        print(b, j, hit, old, new, total)
        if b == 147503:
            assert (j, hit) == (1, 295007)
        if b == 147709:
            assert (j, hit) == (5, 5908361)
        if b == 150827:
            assert (j, hit, new) == (22, 25640591, 1823384177)
        if b == 149197:
            assert (j, hit, new) == (41, None, 3357298704)
    b = 149197
    p = floor(b)
    assert p == 49831799 and prime(p) and pow(2, b, p) == 1
    assert all(pow(2, b, 2*i*b+1) != 1 for i in range(1, 167))
    assert gcd(pow(2, b, 111546435)-1, 111546435) == 1
    for x in (19, 27):
        v = x * pow(2, -163840, p) % p
        a = pow(v, 2, p)
        assert a != 1 and pow(a, 24915899, p) == 1
        print(x, v, a)
    five = 10*(3*16384+2) + 2500*5*((12*16384+8)*5+4) + 2500
    assert deadline(b) - five == 2551337790
    excess = five + 2*b + fee(b, 41, True) + 9 - deadline(b)
    assert excess == 806259317
    print(p, five, deadline(b), excess)


if __name__ == "__main__":
    main()
