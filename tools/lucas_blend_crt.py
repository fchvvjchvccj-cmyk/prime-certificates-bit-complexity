"""按小素数逐块计算整段模平方与完整迹。用途是对照算术，不用宿主时钟替代双栈费用。"""
from math import gcd
from random import Random
from sys import argv

from lucas_blend_lift import ONE, ZERO, plain, plus, product, rem, scale, short_power


def inverse(a, p, m):
    # 已知是单位。先求模素数的逆，再按精度倍增。
    x = pow(a, -1, p)
    h = 1
    while h < m:
        h = min(m, 2*h)
        n = p**h
        x = x*(2-(a % n)*x) % n
    return x


def radical(disc, p, m):
    # 把大的判别式化成 w²δ。二进分支先把奇单位归到模八为一。
    if not disc:
        return 0, 1
    a = 0
    while disc % p == 0:
        disc //= p
        a += 1
    h = m-a
    n = p**h
    c = disc % (8 if p == 2 else p)
    u = disc*inverse(c, p, h) % n
    if p == 2:
        assert (u-1) % 8 == 0
        target = (u-1)//8
        x, s = 0, 0
        if h > 3:
            x, s = target % 2, 1
        while s < h-3:
            s = min(h-3, 2*s)
            modulus = 2**s
            error = (x+2*x*x-target) % modulus
            x = (x-error*inverse(1+4*x, 2, s)) % modulus
        root = 1+4*x
    else:
        assert u % p == 1
        y, s = 1, 1
        while s < h:
            s = min(2*s, h)
            modulus = p**s
            y = y*(3-(u % modulus)*y*y)*((modulus+1)//2) % modulus
        root = u*y % n
    assert (root*root-u) % n == 0
    return root*p**(a//2), c*p**(a % 2)


def series(a, h, p, m, delta, logarithm):
    # 返回整段比值积、前缀积之和与共同分母。分母的 p 部在整数中约掉。
    def split(i, j):
        if i+1 == j:
            t = scale(a, 1-i) if logarithm and i > 1 else a
            return t, t, i
        mid = (i+j)//2
        x, y, r = split(i, mid)
        u, v, w = split(mid, j)
        return product(x, u, delta), plus(scale(y, w), product(x, v, delta)), r*w

    n = p**m
    assert rem(a, p**h) == ZERO and max(a) < p**(2*h)
    _, y, r = split(1, 1+(2*m+h-1)//h)
    while r % p == 0:
        assert rem(y, p) == ZERO
        y, r = (y[0]//p, y[1]//p), r//p
    v = rem(scale(y, inverse(r, p, m)), n)
    return v if logarithm else rem(plus(ONE, v), n)


def jump(z, exponent, p, m, delta):
    # 周期先将长指数压到本块宽度。L 的长度依赖素数的位长和精度的对数。
    n = p**m
    period = (p*p-1)*n
    exponent %= period
    s = 2
    while p**s < m:
        s += 1
    s = min(s, m)
    L = (p*p-1)*p**s
    k, r = divmod(exponent, L)
    out = short_power(z, r, n, delta)
    if not k:
        return out
    u = short_power(z, L, n, delta)
    assert rem(u, p**s) == ONE
    v, h = ZERO, s
    while h < m:
        a = rem(plus(u, (-1, 0)), p**min(m, 2*h))
        v = rem(plus(v, series(a, h, p, m, delta, True)), n)
        x, y = plus(ONE, a)
        inv = scale((x, -y), inverse(x*x-delta*y*y, p, m))
        u = rem(product(u, inv, delta), n)
        h *= 2
    assert u == ONE
    v, h = rem(scale(v, k), n), s
    while h < m:
        a = rem(v, p**min(m, 2*h))
        out = rem(product(out, series(a, h, p, m, delta, False), delta), n)
        v = plus(v, scale(a, -1))
        h *= 2
    assert v == ZERO
    return out


def local(t, e, p, m, trace):
    n = p**m
    t %= n
    if e == 1:
        return t
    if not trace:
        if t % p == 0:
            return 0 if e >= m else short_power((t, 0), e, n, 1)[0]
        return jump((t, 0), e, p, m, 1)[0]
    if p == 2:
        # D₃ 总是偶数。保留整数提升后再除二，避免在模二的环里求二的逆。
        assert e % 3 == 0
        e //= 3
        t = t*(t*t-3)//2 % n
    else:
        t = t*((n+1)//2) % n
    disc = (t*t-1) % n
    w, delta = radical(disc, p, m)
    assert (t*t-w*w*delta) % n == 1
    return 2*jump((t, w), e, p, m, delta)[0] % n


def compute(t, d, n, trace):
    # 不需要预先给因子表。小因子外的余因子不假定为素数。
    assert n >= 2 and d >= 0
    E = (36 if trace else 2)**d
    x, M, r = 0, 1, n

    def merge(value, q):
        nonlocal x, M
        assert gcd(M, q) == 1
        x += M*((value-x)*pow(M, -1, q) % q)
        M *= q
        assert 0 <= x < M and x % q == value

    for p in range(2, n.bit_length()+1):
        if r == 1:
            break
        if r % p:
            continue
        m = 0
        while r % p == 0:
            r //= p
            m += 1
        merge(local(t, E, p, m, trace), p**m)
    if r > 1:
        v = t % r
        for _ in range(d):
            v = plain(v, 1, r) if trace else v*v % r
        merge(v, r)
    assert M == n
    return x


def check(mode):
    rng = Random(381)
    count = 0
    maxbits = 0
    if mode == "small":
        moduli = range(2, 130)
    elif mode == "powers":
        moduli = [p**m for p in (2, 3, 5, 7, 11, 13, 31, 101)
                  for m in (9, 33, 104, 251)]
    elif mode == "mixed":
        moduli = [2**97*3**54*37**12*11**9, 3**111*5**70*1009*1013,
                  2**72*65537**2, 2**163*3**101*5**33*7**28*31**10*47**22,
                  5**80*11**4*17**8*307**2, 6**32+6**16-1]
    else:
        raise ValueError(mode)
    for n in moduli:
        b = n.bit_length()
        maxbits = max(maxbits, b)
        inputs = range(n) if mode == "small" else [
            0, 1, 2, n-2, n-1, 2+n//2, 2+n//3, 2+n//5]+[rng.randrange(n) for _ in range(6)]
        for t in inputs:
            for d in (0, 1, b.bit_length(), b):
                a = compute(t, d, n, True)
                assert a == plain(t, d, n)
                assert a == compute(compute(t, d//2, n, True), d-d//2, n, True)
                x = compute(t, d, n, False)
                assert x == pow(t, 2**d, n)
                assert x == compute(compute(t, d//2, n, False), d-d//2, n, False)
                count += 1
        if b >= 200:
            print("位长、累计对照", b, count, flush=True)
    print("完成", mode, maxbits, count, flush=True)


if __name__ == "__main__":
    check(argv[1])
