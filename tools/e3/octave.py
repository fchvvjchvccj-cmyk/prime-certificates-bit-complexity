"""同一输入上的前筛、短字和双栈公式回归。大输入按已证阶约化指数。"""

from math import gcd, isqrt, prod


def threshold(b):
    v = 0
    while b > 64:
        q = b // 2 + 2
        v += b * (q - 1)
        b = q
    return v


def sample(s, limit):
    primes = [p for p in range(2, limit + 1)
              if all(p % d for d in range(2, isqrt(p) + 1))]
    m = prod(primes)
    length = 206 * (m // 15)
    r = length * (16 * pow(length, -1, 225) % 225)
    step = 225 * length
    x = r + step * ((15 << s) // (16 * step) + 1)
    assert 15 << s < 16 * x and x < 1 << s
    n, a = x**8 // 15, x**3
    b = n.bit_length()
    w = 1 + 3 * b // 8
    z = a - (1 << w)
    assert 0 < z < 1 << w and gcd(n, m) == 1
    assert n % 256 == 17 and n % 103 == 48
    u = (n - 1) // 16
    assert n - u != 1 << (b - 1) and (n - u).bit_count() > 1
    targets = (n, 6560*n+1, 255*n+1, 1679615*n+1, 15*n+1)
    assert [isqrt(v)**2 == v for v in targets] == [False]*4 + [True]
    assert (x*x-2)*(x*x+2)*(x*x+2*x+2)*(x*x-2*x+2) == 15*(n-1)
    assert pow(a, 8, n) == 1
    y = pow(a, u if s <= 410 else u % 8, n)
    assert 1 < pow(y, 4, n) == x**4 < n - 1 and pow(y, 8, n) == 1
    if s <= 410:
        assert pow(a, (n-1)//2, n) == 1
        assert pow(a, (n-1)//4, n) == x**4
    v = threshold(b)
    lower = b * (6*s-5-b//30)
    assert lower > v+b
    print(f"s={s} wheel={limit} b={b} w={w} ones={z.bit_count()} V={v} writes>={lower}")
    k = 13764
    if b >= 2*k:
        t = (b+2*k-1)//(2*k)
        height = 2*k*t
        fixed = b+27*height+1+(9*t+8)*(36*height+2)+2
        assert fixed+1 < v
        print(f"  K={k} prefix={fixed} + tail")
    k = 12*(59+74*(6*5+19))
    if b >= 4*k:
        t = (b+2*k-1)//(2*k)+1
        height = 2*k*t
        stop = b+27*height+1+5*(3*t+3)*(36*height+2)+3
        assert stop < v
        print(f"  K={k} five={stop}")


def ordinary(limit):
    # 独立试除，覆盖素数与普通奇合数。统计各筛单独命中的个数。
    totals = [0] * 6
    for n in range(3, limit, 2):
        prime = all(n % d for d in range(3, isqrt(n) + 1, 2))
        f = (n-1) & (1-n)
        k = f.bit_length()-1
        u = (n-1)//f
        top = n-u == 1 << (n.bit_length()-1)
        count = top and 2 <= k < n.bit_count()
        old = top and not (k % 2 or (n.bit_length()-1) % 2) and u.bit_count() > 1
        extra = n > 17 and isqrt(15*n+1)**2 == 15*n+1
        assert not (prime and (count or old or extra))
        for i, hit in enumerate((prime, not prime, old, count, count and not old, extra)):
            totals[i] += int(hit)
    print("素数、奇合数、偶间距、计数、计数新增、单项十五", *totals)


def compare():
    for k in range(1, 65):
        for p in range(2, 131):
            f = 1 << k
            n = ((1 << (p*k))-1)//(f-1)
            u = (n-1)//f
            assert n-u == 1 << (n.bit_length()-1)
            a, b = n.bit_count(), (f & -f).bit_length()-1
            newer = False
            rounds = 2
            while a or b:
                if (a ^ b) & 1:
                    newer = bool(a & 1)
                a, b = a//2, b//2
                rounds += 1
            assert newer == (p > k) and rounds == max(p, k).bit_length()+2
    print("8256 对间距与项数通过")


if __name__ == "__main__":
    ordinary(100000)
    compare()
    for args in [(400, 97), (401, 173), (16385, 997), (22501, 997)]:
        sample(*args)
