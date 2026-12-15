"""在小帧逐次平方，在大样例只投影到已知素因子，复算十列门的算术和付费。"""
from math import isqrt


def small_frames():
    total = 0
    for b in range(2, 13):
        n = (1 << b) - 1
        prime = all(n % i for i in range(2, isqrt(n) + 1))
        scale = 1 << 50
        inv = pow(scale, -1, n)
        for x in range(2 * n):
            y = x
            first = x * x * inv % n
            for _ in range(b):
                y = y * y * inv % n
            v = x * inv % n
            assert (y == first) == (pow(v, 1 << b, n) == v * v % n)
            assert not prime or y == first
            total += 1
    print("小帧逐次比较", total)


def sample():
    b, k, p = 149197, 16384, 49831799
    n = (1 << b) - 1
    assert n % p == 0 and all(p % j for j in range(2, isqrt(p) + 1))
    assert 147456 <= b and (b + k + 1) // k == 10
    exp = pow(2, b, p - 1)
    assert exp == 1790366
    for mark in (19, 27):
        v = mark * pow(2, -10 * k, p) % p
        first, last = v * v % p, pow(v, exp, p)
        assert first != last
        print("标记、解码、初平方、末平方", mark, v, first, last)
    span = (3 * k + 2) * 10
    convert = (14 * k + 8) * 10 + 4
    reject = 3884816840 + 9 + 190881234 + convert + span + 1
    assert reject == 4078483468 and 2 * (span + 1) == 983082
    print("含停机、距严格时限", reject, 14840381830 - reject)
    for width in range(5, 65):
        for cols in range(13):
            r = 1 << width
            size = ((9 * ((3 * width + 2) * cols + 1) + 3) * r ** (2 * cols) + 1) * 4
            assert size + 3 * 42324 * r**25 <= 131072 * r**25
    # 检查临近帧长度变化的位置，较长帧首个未取列的标记为真。
    for length in (147456, 149197, 163838, 163839, 163840, 163841, 220729):
        columns = (length + k + 1) // k
        assert (columns > 10) == (length > 163838)


if __name__ == "__main__":
    small_frames()
    sample()
