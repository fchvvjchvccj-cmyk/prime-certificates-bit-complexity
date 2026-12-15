"""逐条模拟短字前端，并独立搜索约数矩界的整数参数。仅在云端运行。"""

from __future__ import annotations

from itertools import product
from random import Random


def ceiling_bits(n: int) -> int:
    return (n - 1).bit_length()


def coupon(b: int, w: int, r: int, k: int, j: int) -> tuple[int, ...]:
    """前筛与首投影并集，额外 r 位按比例预留，返回余量与证书。"""
    D = (2 * b + 2) // 3 + 4
    h = k.bit_length() - 1
    length_sum = (h + 2) * k - 2 ** (h + 1)
    u = ceiling_bits(2 * (w + 4))
    tariff = 2 + ceiling_bits(b) + r
    t = (tariff + 4 + u * (2**j - 1) + j - 1) // j
    spill = max(0, (w + 4) * k + 1 - b)
    slack = w * k - (tariff * k + t * length_sum + spill + D)
    return slack, h, k, j, t, u, spill


def best(b: int, w: int, r: int) -> tuple[int, ...]:
    """仅搜索溢出临界点两侧和该点以前的二幂，不声称所有算法的最优性。"""
    m = (b - 1) // (w + 4)
    choices = {max(1, m), m + 1}
    choices.update(2**i for i in range(m.bit_length()))
    return max(coupon(b, w, r, k, j) for k in choices for j in range(1, 9))


def earliest(b: int, r: int) -> tuple[int, ...]:
    for w in range(4, 32 * b.bit_length() ** 2 + 1):
        score = best(b, w, r)
        if score[0] >= 0:
            return (w, *score)
    raise ValueError((b, r))


def width(c: int, b: int) -> int:
    s = b.bit_length()
    return 1 + c * s * (s + 1)


def fee(c: int, b: int) -> int:
    s = b.bit_length()
    steps = ((2 * s + 13 + 6 * c) * s * (s + 1) + 21 * s + 30) // 3
    return 10 * b - 4 * b.bit_count() + 2 * s + 7 + steps


def pack(K: int, b: int, w: int) -> int:
    """从双栈逆序输入到五轨复位，含低阶筛。"""
    n = (b + K + 1) // K
    scan = (20 * K + 8) * n + 4
    return ((5 * n + (w + 4) // K + 7) * scan
            + 11 * b + w + 18 + 3 * (5 * K + 2) * n)


def clocks(b: int) -> tuple[int, int]:
    u = v = 0
    while b > 64:
        q = b // 2 + 2
        u += b * q
        v += b * (q - 1)
        b = q
    return u, v


def inspect() -> None:
    for b in (131072, 131347, 262144, 1048576):
        print("计数", b, "余额,h,k,j,t,u,溢出", *(earliest(b, r) for r in (3, 5)))
        m = 1 + 3 * b // 8
        old = 2 * b + 3 * m + 6 + pack(16384, b, m)
        for c in (3, 8, 16):
            w = width(c, b)
            fixed = fee(c, b) + pack(16384, b, w)
            _, v = clocks(b)
            print("实际前缀", b, c, w, fee(c, b), "核验", fixed + 1, "制证", fixed + w,
                  "比原制证少", old - fixed - w, "后继至V", v - fixed - 1,
                  "计数", best(b, w, 5))


def trace(source: list[int], z: tuple[int, ...], c: int) -> int:
    """左端为栈底。每次读、压、弹和发币只增加一个时钟。"""
    a: list[int] = []
    b: list[int] = []
    t = 0
    used = 0

    def push(stack: list[int], v: int) -> None:
        nonlocal t
        t += 1
        stack.append(v)

    def pop(stack: list[int]) -> int | None:
        nonlocal t
        t += 1
        return stack.pop() if stack else None

    def coin() -> None:
        nonlocal t, used
        t += 1
        push(b, z[used])
        used += 1

    for bit in source:
        t += 1
        push(a, bit)
        push(a, 0)
        while pop(b):
            push(a, 1)
        push(b, 1)
        while pop(a):
            push(b, 0)
    assert a == source
    assert b == [int(i) for i in bin(len(source))[2:]] or not source and not b
    t += 1
    push(a, 0)
    while pop(b) is not None:
        push(a, 1)
    push(a, 0)
    for v in (1, 1, 0):
        push(b, v)
    while True:
        push(b, 0)
        while pop(a):
            push(b, 1)
        step = pop(a)
        push(a, 0)
        if step:
            push(a, 1)
        while pop(b):
            push(a, 1)
        if step:
            for _ in range(2 * c):
                coin()
        elif pop(a):
            push(a, 0)
        else:
            coin()
            push(b, 1)
            break
    assert used == len(z) == width(c, len(source))
    assert a == source and b == [1, 1, 0, *z, 1]
    assert t + 1 == fee(c, len(source))
    return t + 1


def regression() -> None:
    rng = Random(33222)
    runs = 0
    for n in range(16):
        bits = list(map(int, reversed(bin(n)[2:]))) if n else []
        for c in range(2):
            for z in product((0, 1), repeat=width(c, len(bits))):
                trace(bits, z, c)
                runs += 1
    for b in [*range(70), 127, 128, 2047, 2048, 131071, 131072, 131347, 262144]:
        source = [rng.getrandbits(1) for _ in range(b)]
        if b:
            source[-1] = 1
        for c in (1, 3, 16, 32):
            sample = tuple(rng.getrandbits(1) for _ in range(width(c, b)))
            trace(source, sample, c)
            runs += 1
    for b in [131072, 131347, *(2**s + k for s in range(18, 301)
                                    for k in (-1, 0, 1))]:
        s = b.bit_length()
        w = width(3, b)
        k = b // (w + 4) + 1
        h = (k - 1).bit_length() - 1
        u = (s + 30) // 4
        t = (s + 12 + 3 * u) // 2
        assert 2**h <= k <= 2**(h + 1)
        assert 2 * (w + 4) <= 2**u
        assert 2 * t >= 7 + ceiling_bits(b) + 4 + 3 * u
        toll = (7 + ceiling_bits(b)) * k + t * ((h + 2) * k - 2**(h + 1))
        assert toll + (w + 4) * k + 1 - b + (2 * b + 2) // 3 + 4 <= w * k
        old_w = 1 + 3 * b // 8
        old = 2 * b + 2 * old_w + 6 + pack(16384, b, old_w)
        assert fee(3, b) + pack(16384, b, w) + 31 * b <= old
    print("抽样轨迹通过", runs)


if __name__ == "__main__":
    regression()
    inspect()
