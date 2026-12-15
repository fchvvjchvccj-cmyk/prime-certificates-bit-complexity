"""云端独立回归，位列扫描与二进制间隔定义交叉核对。"""
from math import gcd, isqrt
from random import Random


def oracle(n):
    w = bin(n)[2:]
    r = w.count("1")
    if r < 2:
        return False
    h, rem = divmod(len(w)-1, r-1)
    return rem == 0 and 2 <= h < r and ((1 << h)-1)*n + 1 == 1 << (h*r)


def scan(n):
    assert n > 1 and n % 2
    low = bin(n)[2:][::-1]
    data = bytearray(int(x) for x in low[1:])
    flags = bytearray([1])*len(data)
    count, tie = 0, False
    while True:
        count += 1
        ref, k, t, more, same = None, 0, 0, False, True
        for i, d in enumerate(data):
            if d:
                if ref is None:
                    ref = k
                same &= ref == k
                k = 0
                t += flags[i]
                flags[i] = int(t % 256 == 0 and flags[i])
            elif flags[i]:
                k = (k+1) % 256
                flags[i] = int(k == 0)
                more |= k == 0
        assert k == 0 and ref is not None
        tie = t % 256 > ref or (t % 256 == ref and tie)
        if not same or not more:
            hit = same and ref > 0 and (t >= 256 or tie)
            break
    assert hit == oracle(n)
    b = n.bit_length()
    assert count <= (b.bit_length()+7)//8
    assert bytes(data) == bytes(int(x) for x in low[1:])
    # 奇数入口、整数带、转栈、扫描、原数复位、后继停机和验证尾部。
    fee = 1 + 2*b + (4*(b-1)+3) + count*(12*(b-1)+4) + (4*(b-1)+2) + 2
    assert fee == (10+12*count)*b - 8*count
    if b >= 131072:
        assert 2048*fee <= b*b
    return hit, count, fee


def rep(h, r):
    return ((1 << (h*r))-1)//((1 << h)-1)


def prime(x):
    return x >= 2 and all(x % i != 0 for i in range(2, isqrt(x)+1))


def run():
    hits = 0
    for n in range(3, 65536, 2):
        if scan(n)[0]:
            assert not prime(n)
            hits += 1
    print("小奇数 32767，命中", hits)
    rng = Random(371913)
    for _ in range(1000):
        gaps = [rng.randrange(1, 1600) for _ in range(rng.randrange(1, 10))]
        n = 1
        for h in gaps:
            n = (n << h) | 1
        scan(n)
    for h in (1, 2, 3, 7, 255, 256, 257, 258, 361, 362, 363, 511, 512, 513):
        for r in (2, h, h+1, h+2, 2*h+1):
            if r > 1:
                assert scan(rep(h, r))[0] == (2 <= h < r)
    print("随机 1000，块长、计数并列及跨字节边界通过")
    for h, r in [(3, 43717), (5, 26641), (362, 364), (367, 733), (131071, 2)]:
        n = rep(h, r)
        b = n.bit_length()
        assert b >= 131072
        hit, j, fee = scan(n)
        print(f"h={h} r={r} b={b} 命中={hit} 轮数={j} 含停机和验证尾部={fee}")
        if h == 367:
            assert prime(r) and gcd(h, r) == 1 and pow(2, h, r) != 1
            assert n % ((1 << r)-1) == 0
            u = (n-1)//((n-1) & (1-n))
            assert u % (h*r) == 0 and pow(2, h*r, n) == 1
            assert all((n*((1 << k)-1)+1).bit_count() != 1 for k in range(2, 362))
            # 只核对旧前筛的缩放条件，不把未执行的抽样加进新筛时钟。
            R = 1 << (16384*((b+16385)//16384))
            c = pow(R, -1, n)
            w = 1+3*b//8
            for tag in range(8):
                x = 8*((1 << w)+tag)+3
                assert gcd(x, n) == 1 and pow(x*c % n, 12, n) != 1
            print("367 位间距例通过底数 2 强测、旧 360 路及八类缩放前筛")
    # 全部零数的低字节相同，第一次分歧位于第三字节。
    for diff, j in ((1, 1), (256, 2), (65536, 3)):
        n = (((1 << (65537+diff)) + 1) << 65537) + 1
        assert scan(n)[:2] == (False, j)
    print("首轮、第二轮、第三轮分歧均提前退出，全部通过")


if __name__ == "__main__":
    run()
