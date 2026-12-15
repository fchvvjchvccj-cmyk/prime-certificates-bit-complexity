"""云端回归。以等比级数恒等式交叉检查逐字节扫描和三项补筛。"""
from math import gcd, isqrt
from random import Random


def prime(x):
    return x > 1 and all(x % d for d in range(2, isqrt(x)+1))


def rep(h, r):
    return ((1 << (h*r))-1)//((1 << h)-1)


def oracle(n):
    b, r = n.bit_length(), n.bit_count()
    h, rem = divmod(b-1, r-1)
    if rem or ((1 << h)-1)*n+1 != 1 << (h*r):
        return False, False, False
    old = 1 < h < r
    if r == 2:
        allowed = h & (h-1) == 0
    else:
        allowed = (prime(r) if r <= 256 else r % 2 == 1) and any(
            pow(r, i, 256) == h % 256 for i in range(128))
    hit = old or not allowed
    return old, hit, hit or (r == 3 and h > 256 and h % 19 == 0)


def scan(n):
    assert n > 1 and n % 2
    b = n.bit_length()
    gaps = [len(s) for s in bin(n)[2:][::-1].split("1")[1:-1]]
    t = len(gaps)
    same = all(a % 256 == gaps[0] % 256 for a in gaps)
    slow = same and max(gaps) >= 256 and (t != 1 or gaps[0] % 256 == 255)
    force = slow and t == 2 and (b-1) % 19 == 0
    tie, binary, good = False, t == 1, True
    j = 0
    while True:
        if slow:
            j += 1
        ref = gaps[0] % 256
        if any(a % 256 != ref for a in gaps):
            hit = patch = False
            break
        if j <= 1 and not binary:
            good = prime(t+1) if t < 256 else t % 2 == 0
            a = 1
            orbit = set()
            for _ in range(128):
                orbit.add(a)
                a = a*(t % 256+1) % 256
            good &= (ref+1) % 256 in orbit
        tie = t % 256 > ref or (t % 256 == ref and tie)
        if max(gaps) < 256:
            if binary:
                good &= ref+1 in {1 << i for i in range(9)}
            hit = (ref > 0 and (t >= 256 or tie)) or not good
            patch = hit or force
            break
        if not slow:
            assert binary and ref != 255
            hit = patch = True
            break
        if binary:
            good &= ref == 255
        gaps, t = [a//256 for a in gaps], t//256
    old, base, extra = oracle(n)
    assert (hit, patch) == (base, extra) and (not old or hit)
    assert (j == 0 or 2 <= j <= (b.bit_length()+7)//8) and bool(j) == slow
    # 未命中时仅为后继恰付一步时的示意总价。
    fee = 1 + 2*b + 2
    if slow:
        fee += 4*(b-1)+3 + j*(12*(b-1)+4) + 4*(b-1)+2
        assert fee == (10+12*j)*b-8*j
    if b >= 131072:
        assert 2048*fee <= b*b
    return old, hit, patch, j, fee


def marked(n, w):
    b = n.bit_length()
    k = 16384
    R = 1 << (k*((b+k+1)//k))
    assert 4*n <= R <= 4*(1 << k)*n
    s = pow(R, -1, n)
    def ok(i, r):
        x = 8*(8*((1 << w)+i)+r)+3
        assert x % 64//8 == r and 0 < x < n
        return gcd(x, n) == 1 and pow(x*s % n, 12, n) != 1
    return [next(i for i in range(min(129, 1 << w)) if ok(i, r)) for r in range(8)]


def run():
    counts = [0, 0, 0]
    for n in range(3, 65536, 2):
        result = scan(n)
        assert not result[2] or not prime(n)
        for i in range(3):
            counts[i] += result[i]
    print("32767 个奇数，原版、增强、补筛命中", counts)
    rng = Random(20261213)
    for _ in range(1000):
        n = 1
        for _ in range(rng.randrange(1, 10)):
            n = (n << rng.randrange(1, 1200)) | 1
        scan(n)
    for h in (1, 2, 3, 19, 255, 256, 257, 266, 511, 512, 513, 65536, 65537):
        for r in (2, 3, 4, 19, 255, 256, 257, 258, 513) if h < 1000 else (2, 3, 4):
            scan(rep(h, r))
        for delta in (1, 256, 65536, 19*256):
            assert not scan((1 << (2*h+delta))+(1 << h)+1)[2]
    # 额外条件满足但两段不相等，必须放行。
    assert scan((1 << (2*266+19*256))+(1 << 266)+1)[2:4] == (False, 2)
    print("随机与边界路径通过。以下依次列间距、项数、位长、三版命中、扫描轮数、一步后继总价")
    for h, r in [(131071, 2), (3, 43717), (5, 26641), (367, 733), (131072, 2)]:
        n = rep(h, r)
        print(h, r, n.bit_length(), scan(n))
    for c, d in [(19, 3**8), (163, 3**6)]:
        h = c*d
        n = rep(h, 3)
        b = n.bit_length()
        div = rep(d, 3)
        assert 1 < div < n and n % div == 0
        # n-1 的奇部为 2^h+1，先将指数约到 3h 以内。
        assert pow(2, 3*h, n) == 1 and pow(2, h, 3*h) == 3*h-1
        result = scan(n)
        assert result[1:4] == (False, c == 19, 3)
        print(h, 3, b, result, "真因子位长", div.bit_length())
        for w in (1+3*b.bit_length()*(b.bit_length()+1)-3, 1+3*b//8-3):
            print("自由位", w, "八类首个合格字", marked(n, w))

    # 无界族的 k=2 项。用 2^(3h)≡1 消去蒙哥马利缩放，避免超长除法。
    u = 3**2
    c = 2**(2*u)-2**u+1
    h = u*c
    n = (1 << (2*h))+(1 << h)+1
    b = n.bit_length()
    assert n % rep(27, 3) == 0 and n > rep(27, 3)
    assert pow(2, h, 3*h) == 3*h-1 and ((1 << h)-1)*n+1 == 1 << (3*h)
    assert all(gcd(n, d) == 1 and (gcd(d, 6) > 1 or (b-1) % d) for d in range(2, 28))
    result = scan(n)
    assert result[1:4] == (False, False, 3)
    w = 1+3*b.bit_length()*(b.bit_length()+1)-3
    e = 16384*((b+16385)//16384)
    residue = 1 << (12*e % (3*h))
    assert residue < n
    choices = []
    for r in range(8):
        for i in range(129):
            x = 8*(8*((1 << w)+i)+r)+3
            assert x**12 < n and x % 64//8 == r
            if gcd(x, n) == 1 and x**12 != residue:
                choices.append(i)
                break
    assert len(choices) == 8
    print("无界族 k=2", h, 3, b, result, "自由位", w, "八类首个合格字", choices)


if __name__ == "__main__":
    run()
