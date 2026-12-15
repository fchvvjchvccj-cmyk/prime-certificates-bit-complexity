"""独立复算双轨因子筛、首次命中与证书时限。仅在云端执行。"""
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
    return 2 * (4 * (b.bit_length() + 4) - b % 4) * b + 1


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
    r = 0
    for _ in range(b):
        r = 2 * r + 1 if r < h else 2 * (r - h)
    assert r == (pow(2, b, 2*h+1) - 1) % (2*h+1)
    return r == 0


def charge(b, j):
    s = b.bit_length()
    w = 2*s + 3
    return (33*b + 14*s - 16*b.bit_count() + 23 + j*(b+1)*(28*w+4)
            + (b if j == s+3 else 0) + 7*w + 2)


def previous(b):
    s = b.bit_length()
    w = 2*s+1
    return (29*b + 12*s - 14*b.bit_count() + 8 + (s+1)*(b+1)*(24*w+4)
            + b + 6*w + 2)


def inspect(b):
    s = b.bit_length()
    i = next((d for d in range(2, isqrt(b)+1) if b % d == 0), b)
    trips = i + sum(b // d for d in range(2, min(b, i+1))) - (i != b)
    initial = 11*b - 4*b.bit_count() + 11*s + 6 + trips*(16*s+4) + i
    hit, j = None, 0
    if b == i:
        for j in range(1, s+4):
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
    extra = charge(b, j) if j else 0
    t = initial + extra
    if b >= 131072:
        assert 4*(t+3) <= b*b
    return j, hit, extra, t


def main():
    for b in range(2, 513):
        inspect(b)
    for e in range(17, 257):
        for b in [1 << e, (1 << (e+1))-1]:
            s = b.bit_length()
            assert 5*charge(b, s+3) <= 7*previous(b)
            cap = 570+(s+2)*(16*s+4)+(s+3)*(56*s+88)
            assert (300 if e >= 24 else 4)*cap <= b
    for b in [131072, 131073, 147503, 147709, 150827, 220729]:
        j, hit, extra, total = inspect(b)
        print(b, j, hit, extra, total)
        if b == 147503:
            assert (j, hit) == (1, 295007)
        if b == 147709:
            assert (j, hit, extra) == (5, 5908361, 814325603)
        if b == 150827:
            assert (j, hit, extra) == (21, None, 3476585772)
    b = 150827
    p = floor(b)
    assert p == 25640591 and prime(p) and pow(2, b, p) == 1
    assert all(pow(2, b, 2*i*b+1) != 1 for i in range(1, 85))
    assert gcd(pow(2, b, 111546435)-1, 111546435) == 1
    for x in (19, 27):
        v = x * pow(2, -163840, p) % p
        a = pow(v, 2, p)
        assert a != 1 and pow(a, 12820295, p) == 1
        print(x, v, a)
    five = 10*(3*16384+2) + 2500*5*((12*16384+8)*5+4) + 2500
    assert deadline(b) - five == 2877290064
    excess = five + 2*b + charge(b, 21) + 9 - deadline(b)
    assert excess == 599597371
    print(p, five, deadline(b), excess)


if __name__ == "__main__":
    main()
