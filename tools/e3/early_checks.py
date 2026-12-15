"""复验结构筛、滚动乘积、强伪素数与八个标记类。只在云端执行。"""
from math import gcd, isqrt, prod


def prime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n) + 1))


def observe(n, h, width, columns):
    """逐列乘加。累积只区分零、一个置位、两个以上置位。"""
    k = (1 << h) - 1
    carry, count = 1, 0
    for _ in range(columns):
        n, digit = divmod(n, 1 << width)
        carry, low = divmod(k * digit + carry, 1 << width)
        assert carry <= k
        count = min(2, count + low.bit_count())
    assert n == 0
    return count + carry.bit_count() == 1


def select(n):
    width = 16384
    mask = (1 << width) - 1
    low = n & mask
    options = [h for h in range(2, 362) if (((1 << h)-1)*low + 1) & mask == 0]
    assert len(options) <= 1
    h = options[0] if options else 2
    return h, observe(n, h, width, (n.bit_length()+width+1)//width)


def bank_tests():
    for h in range(2, 363):
        r = 1 + (131071+h-1)//h
        n = ((1 << (r*h))-1)//((1 << h)-1)
        assert n.bit_length() >= 131072
        j, hit = select(n)
        assert hit == (h <= 361)
        if hit:
            assert h == j
        # 高位破坏周期，最低列和原数一致。
        j2, hit2 = select(n ^ (1 << 65536))
        assert j2 == j and not hit2
    print("首列选路 360 种命中，越界 362 漏过，361 种高位扰动均不命中")


def small():
    checks = 0
    for n in range(1, 8192, 2):
        b = n.bit_length()
        for h in range(2, 11):
            hit = (((1 << h) - 1) * n + 1).bit_count() == 1
            for width in (3, 5, 8):
                assert observe(n, h, width, (b + width + 1) // width) == hit
                checks += 1
            if hit and h * h < b:
                assert not prime(n)
        xs = [q for q in range(2, b*b+1) if prime(q)]
        a = 1 % n
        for q in xs:
            a = (a * (q % n)) % n
        assert a == prod(xs) % n
        assert (gcd(n, a) == 1) == all(gcd(n, q) == 1 for q in xs)
    assert prime(73) and observe(73, 3, 3, 3)
    n = ((1 << 39) - 1) // 7
    assert n % ((1 << 13) - 1) == 0 and pow(2, (n-1) >> 3, n) == 1
    print(f"逐列对照 {checks}，滚动乘积 4096，保护例 73，直接强测试 h=3 r=13")


def witness(h, period):
    k = (1 << h) - 1
    assert period == sum(gcd(j, h*k) == 1 for j in range(h*k))
    r = 1 + period * ((131071 + h*period - 1) // (h*period))
    while not prime(r):
        r += period
    assert r > (1 << h)
    n, rem = divmod((1 << (h*r)) - 1, k)
    b = n.bit_length()
    assert rem == 0 and b >= 131072 and b > h*h
    assert n % ((1 << r) - 1) == 0
    u = (n-1) // ((n-1) & (1-n))
    # 用已验证的周期约化大指数，未模拟大整数逐轮投影费用。
    assert u % 2 and u % (h*r) == 0 and pow(2, h*r, n) == 1
    width, w = 16384, 1 + 3*b//8
    columns = (b + width + 1) // width
    assert select(n) == (h, True)
    assert all(not observe(n, j, width, columns) for j in range(2, h))
    inv = pow(1 << (columns*width), -1, n)
    indices = []
    for tag in range(8):
        for j in range(128):
            i = 8*j + tag
            x = 8*((1 << w) + i) + 3
            a = x*inv % n
            if gcd(x, n) == 1 and pow(a, 12, n) != 1:
                assert i < 1 << w and (x % 64)//8 == tag and gcd(a, n) == 1
                y = a
                for mul in (a, a, None, None, a):
                    y = (y*(y if mul is None else mul)) % n
                assert y == pow(a, 13, n) and y != a
                indices.append(i)
                break
        else:
            raise AssertionError(tag)
    price = (20*width+8)*columns+4
    assert price <= 26*b
    print(f"h={h} r={r} b={b} N={columns} w={w} 字={indices} 独立筛={price}")


if __name__ == "__main__":
    small()
    bank_tests()
    witness(3, 12)
    witness(5, 120)
