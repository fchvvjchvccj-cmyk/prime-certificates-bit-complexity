"""独立复核动态因子、余数递推、回退和双标记时钟。仅在云端执行。"""
from math import gcd, isqrt


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def deadline(b):
    cost = 0
    while b > 64:
        q = b // 2 + 2
        cost += b * (q - 1)
        b = q
    return cost


def test_factor(b, k):
    h = k * b
    r = 0
    for _ in range(b):
        r = 2*r + 1 if r < h else 2*(r-h)
    assert r == (pow(2, b, 2*h+1) - 1) % (2*h+1)
    return r == 0 and b >= 8


def inspect(b):
    s = b.bit_length()
    w = 2*s + 1
    i = next((d for d in range(2, isqrt(b)+1) if b % d == 0), b)
    trips = i + sum(b // d for d in range(2, min(b, i+1))) - (i != b)
    first = 11*b - 4*b.bit_count() + 11*s + 6 + trips*(16*s+4) + i
    hit = None
    extra = 0
    if i == b:
        assert prime(b)
        for k in range(1, s+2):
            if test_factor(b, k):
                hit = k
                break
        iters = hit or (s+1)
        block = (b+1)*(24*w+4)
        count = 29*b+12*s-14*b.bit_count()
        extra = count+8+iters*block+(b if iters == s+1 else 0)+6*w+2
        if b >= 8:
            threshold = 2*(s+2)*b+1
            # 只构造一条完整整数，用它独立检查所有小素因子。
            if b <= 512:
                n = (1 << b) - 1
                found = next((q for q in range(2, threshold) if n % q == 0), None)
                assert found == (None if hit is None else 2*hit*b+1)
    reject = i < b or hit is not None
    if b <= 19 and reject:
        assert not prime((1 << b)-1)
    t = first+extra
    cap = (13*b+11*s+9+b*(s+2)*(16*s+4)+29*b+12*s+8
           +(s+1)*(b+1)*(24*w+4)+b+6*w+2)
    assert t+3 <= cap
    if b >= 131072:
        assert 4*cap <= b*b
    return reject, i, hit, first, extra, t, cap


def main():
    for b in range(2, 513):
        inspect(b)
    for b in [131072, 131073, 147503, 147709, 220729]:
        print(b, *inspect(b))
    assert inspect(147503)[:3] == (True, 147503, 1)
    assert inspect(220729)[4] == 0
    for e in range(17, 257):
        s = e+1
        fac = 260+(s+2)*(16*s+4)+(s+1)*(48*s+28)
        assert (300 if e >= 24 else 4)*fac <= 2**e
    b = 147709
    p = 2*(b.bit_length()+2)*b+1
    assert inspect(b)[:3] == (False, b, None)
    assert prime(p) and pow(2, b, p) == 1
    assert gcd(pow(2, b, 111546435)-1, 111546435) == 1
    for x in [19, 27]:
        v = x*pow(2, -163840, p) % p
        a = pow(v, 8, p)
        assert a != 1 and pow(a, 738545, p) == 1
        print(x, v, a)
    five = 10*(3*16384+2)+3188*5*((12*16384+8)*5+4)+3188
    excess = five+2*b+inspect(b)[4]+9-deadline(b)
    assert excess == 3633135403
    print(p, five, deadline(b), excess)


if __name__ == "__main__":
    main()
