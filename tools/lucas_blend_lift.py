"""模 5^m 的整段幂。精确分子和分母分治，独立递推只作对照。"""
from random import Random

ONE = (1, 0)
ZERO = (0, 0)


def plus(x, y):
    return x[0]+y[0], x[1]+y[1]


def scale(x, c):
    return x[0]*c, x[1]*c


def rem(x, n):
    return x[0] % n, x[1] % n


def product(u, v, delta):
    a, b = u
    x, y = v
    return a*x+delta*b*y, b*x+a*y


def unit_inverse(t, m):
    x = next(j for j in range(1, 5) if j*t % 5 == 1)
    s = 1
    while s < m:
        s = min(2*s, m)
        x = x*(2-(t % 5**s)*x) % 5**s
    return x


def inv(u, m, delta):
    a, b = u
    return rem(scale((a, -b), unit_inverse(a*a-delta*b*b, m)), 5**m)


def short_power(x, e, n, delta):
    a = ONE
    while e:
        if e & 1:
            a = rem(product(a, x, delta), n)
        x = rem(product(x, x, delta), n)
        e //= 2
    return a


def series(x, s, m, delta, log):
    # R 记录连续比值的积，S 记录所有非空前缀积的和，二者共享正分母。
    def split(a, b):
        if b-a == 1:
            num = scale(x, 1-a) if log and a > 1 else x
            return num, num, a
        mid = (a+b)//2
        p, q, r = split(a, mid)
        u, v, w = split(mid, b)
        return product(p, u, delta), plus(scale(q, w), product(p, v, delta)), r*w
    assert rem(x, 5**s) == ZERO and max(x) < 5**(2*s)
    count = (2*m+s-1)//s
    _, y, den = split(1, count+1)
    # 先在整数上精确除去分母的五部，剩余单位才可求逆。
    while den % 5 == 0:
        assert rem(y, 5) == ZERO
        den //= 5
        y = (y[0]//5, y[1]//5)
    y = rem(scale(y, unit_inverse(den, m)), 5**m)
    return y if log else rem(plus(y, ONE), 5**m)


def jump(x, e, m, delta):
    # 单位群模五的指数整除 120。先将底数送进深度至少为 s 的主单位群。
    s = m.bit_length()
    n = 5**m
    L = 120*5**(s-1)
    k, r = divmod(e, L)
    ans = short_power(x, r, n, delta)
    u = short_power(x, L, n, delta)
    assert rem(u, 5**s) == ONE
    t, v = s, ZERO
    while t < m:
        a = rem(plus(u, (-1, 0)), 5**min(2*t, m))
        v = rem(plus(v, series(a, t, m, delta, True)), n)
        u = rem(product(u, inv(plus(ONE, a), m, delta), delta), n)
        t *= 2
    assert u == ONE
    v = rem(scale(v, k), n)
    t = s
    while t < m:
        a = rem(v, 5**min(2*t, m))
        ans = rem(product(ans, series(a, t, m, delta, False), delta), n)
        v = plus(v, scale(a, -1))
        t *= 2
    assert v == ZERO
    return ans


def normalize(d, m):
    # d=w²δ，δ 只取四种小整数，避免分治叶子重复携带全宽常数。
    if not d:
        return 0, 1
    a = 0
    while d % 5 == 0:
        a += 1
        d //= 5
    c = 1 if d % 5 in (1, 4) else 2
    u = d*unit_inverse(c, m-a) % 5**(m-a)
    y = next(j for j in range(1, 5) if j*j*u % 5 == 1)
    s = 1
    while s < m-a:
        s = min(2*s, m-a)
        p = 5**s
        y = y*(3-(u % p)*y*y)*((p+1)//2) % p
    return (u*y % 5**(m-a))*5**(a//2), c*5**(a % 2)


def trace(t, d, m):
    n = 5**m
    disc = (t*t-4) % n
    w, delta = normalize(disc, m)
    assert w*w*delta % n == disc
    z = rem(scale((t, w), (n+1)//2), n)
    a, _ = jump(z, 36**d, m, delta)
    return 2*a % n


def square(x, d, m):
    if x % 5:
        return jump((x, 0), 2**d, m, 1)[0]
    if 2**d >= m:
        return 0
    return short_power((x, 0), 2**d, 5**m, 1)[0]


def plain(t, d, n):
    for _ in range(2*d):
        t = (t*(t*t-3))**2 % n
        t = (t-2) % n
    return t


def check():
    rng = Random(38)
    count = 0
    for m in (1, 2, 3, 4, 7, 15, 33, 72, 160, 400, 800):
        n = 5**m
        b = n.bit_length()
        cases = list(range(n)) if m <= 4 else [0, 1, 2, n-2, n-1, 2+5**(m-1),
                n-2-5**(m//2)]+[rng.randrange(n) for _ in range(8)]
        types = set()
        for x in cases:
            types.add(normalize((x*x-4) % n, m)[1])
            for d in (0, 1, b.bit_length(), int(b**0.5), b):
                v = trace(x, d, m)
                assert v == plain(x, d, n)
                assert v == trace(trace(x, d//2, m), d-d//2, m)
                assert square(x, d, m) == pow(x, 2**d, n)
                count += 1
        print("精度、位数、判别式类别、累计对照", m, b, sorted(types), count, flush=True)


if __name__ == "__main__":
    check()
