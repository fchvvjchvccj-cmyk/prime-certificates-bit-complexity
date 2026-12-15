"""在云端交叉检查等距扫描、双标记漏筛与五列段费用。"""
from math import gcd
from random import Random

from shape_checks import prime, scan as previous


def direct(gaps):
    r = len(gaps)+1
    h = gaps[0]+1
    if any(a+1 != h for a in gaps):
        return False
    while h % r == 0:
        h //= r
    return h != 1 or not prime(r)


def walk(gaps):
    r = len(gaps)+1
    assert 3 <= r <= 256
    if any(a % 256 != gaps[0] % 256 for a in gaps):
        return False, 0
    radix = r**8
    good = prime(r)
    j = 0
    slow = max(gaps) >= 256
    while True:
        j += int(slow)
        digit = gaps[0] % radix
        if any(a % radix != digit for a in gaps):
            return False, j
        if max(gaps) < radix:
            return not (good and digit+1 in {r**i for i in range(9)}), j
        good &= digit+1 == radix
        gaps = [a//radix for a in gaps]


def compare(n):
    b, r = n.bit_length(), n.bit_count()
    old = previous(n)
    if not 3 <= r <= 256:
        return old[2], old[2], old[3], old[4]
    gaps = [len(s) for s in bin(n)[2:][::-1].split("1")[1:-1]]
    hit, j = walk(gaps)
    assert hit == direct(gaps) and (not old[2] or hit)
    assert j <= (b.bit_length()+7)//8
    cost = (10+12*j)*b-8*j if j else 2*b+3
    if b >= 131072:
        assert 2048*cost <= b*b
    return old[2], hit, j, cost


def ceiling(b):
    v = 0
    while b > 64:
        q = b//2+2
        v += b*(q-1)
        b = q
    return v


def clock(b, k=16384):
    count = (b+k+1)//k
    full = (20*k+8)*count+4
    load = 6*b+3+5*b+8+count*(5*k+2)
    feed = 6+full
    turn = 2*(5*k+2)*count+2
    guard = (5*count+6)*full
    h = 2*b+9+load+feed+turn+guard
    t = ceiling(b)-h-1
    assert 3*k*t+300*b*b+375*k*b < 2*k*b*b
    assert 30*(t//full+5*count+6) < b
    return count, h, t, t//full


def example(b, factor, k=16384):
    n = (1 << b)-1
    assert b % factor == 0 and 1 < factor < b and b % 2
    div = (1 << factor)-1
    assert 1 < div < n and n % div == 0
    assert pow(2, b-1, b) == 1
    assert pow(2, (b-1)//((b-1) & -(b-1)), b) == 1
    # n−1 的奇部是 2^(b−1)−1，利用 2^b≡1 缩短指数。
    assert pow(2, (pow(2, b-1, b)-1) % b, n) == 1
    assert n.bit_count() == b > 256 and b & 1
    m = 111546435
    count, h, t, trips = clock(b)
    state, shift = 0, 1
    for i in range(count):
        digit = (n >> (i*k)) & ((1 << k)-1)
        state = (state+shift*digit) % m
        shift = (shift << k) % m
    assert state == n % m and gcd(m, state) == 1
    print("位长、真因子指数、列数、H、V、最大后端步数、全宽往返上限",
          b, factor, count, h, ceiling(b), t, trips)
    frame = (14*k+8)*count+4

    def local(length):
        return 10*(3*k+2)+((length*count+1)//2)*((12*k+8)*(count-5)+4)+length

    def spent(length):
        return h+frame+length+local(length)

    limit = max(i for i in range(1, 3189) if spent(i) < ceiling(b))
    assert spent(limit) < ceiling(b) <= spent(limit+1)
    print("仅收单段时的最大长度及两侧总价", limit, spent(limit), spent(limit+1))
    for bit in (0, 1):
        x = 0
        for at, value in enumerate((1, 1, 0, bit, 1)):
            x += value << at
        assert x in (19, 27) and gcd(x, n) == 1
        decoded = x * pow(2, (-k*count) % b, n) % n
        assert (decoded << (k*count)) % n == x
        assert pow(decoded, 12, n)*x % n != x
        # 真因子上不为正负一即可证明整模也不为正负一，因子不输入验证器。
        v = decoded % div
        length = 3188
        for _ in range(length+1):
            assert v not in (1, div-1)
            v = v*v % div
        print("标记、五列换帧、写带、整段、超出 V", x, frame, length, local(length), spent(length)-ceiling(b))


def main():
    assert clock(131072)[1] == 157274050
    counts = [0, 0]
    for n in range(3, 65536, 2):
        old, hit, _, _ = compare(n)
        assert not hit or not prime(n)
        counts[0] += int(old)
        counts[1] += int(hit)
    print("32767 个小奇数，模 19 版和新版命中", counts)
    rnd = Random(1221)
    for r in range(3, 257):
        for i in (0, 1, 7, 8, 9, 16, 25, 48):
            for delta in (-1, 0, 1):
                h = r**i+delta
                if not h:
                    continue
                gaps = [h-1]*(r-1)
                assert walk(gaps)[0] == direct(gaps)
                gaps[-1] += 256*r**16
                assert not walk(gaps)[0]
    for _ in range(1000):
        n = 1
        for _ in range(rnd.randrange(1, 12)):
            n = n << rnd.randrange(1, 1200) | 1
        compare(n)
    print("254 种项数的幂边界、高位差异及随机回归通过")
    for h in [124659, 118827, 2354697, 3**11]:
        n = (1 << (2*h))+(1 << h)+1
        print("三项间距、位长、旧命中、新命中、轮数、含停机或一步后继", h, n.bit_length(), compare(n))
    example(220729, 103)


if __name__ == "__main__":
    main()
