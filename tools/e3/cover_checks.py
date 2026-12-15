"""为同一次漏筛检验结构约束。大数用同余投影，小数直接逐因子核验。"""
from itertools import combinations
from math import gcd, isqrt, lcm, prod


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def strong(a, n):
    t = n-1
    while t % 2 == 0:
        t //= 2
    x = pow(a, t, n)
    if x == 1:
        return True
    while t < n-1:
        if x == n-1:
            return True
        t *= 2
        x = x*x % n
    return False


def split_five(n, factors):
    # 直接按 Fibonacci 伴随矩阵的二进制幂，验证分裂的 Lucas 条件。
    def mul(a, b):
        s, t = a
        u, v = b
        return ((s*u+t*v) % n, (s*v+t*u+t*v) % n)
    def power(k):
        ans, x = (1, 0), (0, 1)
        while k:
            if k % 2:
                ans = mul(ans, x)
            x = mul(x, x)
            k //= 2
        return ans
    assert all(pow(5, (p-1)//2, p) == 1 for p in factors)
    assert power(n-1) == (1, 0)
    s, t = power((n-1)//2)
    assert t == 0 or (2*s+t) % n == 0


def search():
    for t, u in combinations(range(5, 42, 4), 2):
        if gcd(t, u) > 1:
            continue
        for k in range(3, 500000, 6):
            if (1+u+2*k*u) % t or (1+t+2*k*t) % u:
                continue
            ps = [2*h*k+1 for h in (1, t, u)]
            if any(p % 5 not in (1, 4) for p in ps) or not all(map(prime, ps)):
                continue
            if not all(len({pow(a, (p-1)//2, p) == 1 for p in ps}) == 1
                       for a in (2, 3, 5, 19)):
                continue
            if all(pow(a*pow(2, -16384, p), 12, p) != 1 for p in ps for a in (19, 27)):
                return ps
    raise AssertionError("未找到候选")


def carmichael():
    ps = search()
    n = prod(ps)
    assert n == 83828294551 and len(set(ps)) == 3
    assert gcd(n, 111546435) == 1
    assert (n-1) % lcm(*(p-1 for p in ps)) == 0
    assert n % 4 == 3
    split_five(n, ps)
    for a in (2, 3, 5, 19, 27):
        assert strong(a, n)
    for a in (19, 27):
        x = a * pow(2, -16384, n) % n
        assert strong(x, n) and pow(x, n+1, n) == x*x % n
        assert all(p % 4 == 3 and pow(x, 12, p) != 1 for p in ps)
    assert not strong(7, n)
    print("有限 Carmichael 样例", n, ps, "底数 7 拒绝")


def masks():
    b = 67
    n = (1 << b)-1
    ps = [193707721, 761838257287]
    assert prime(b) and prod(ps) == n and all(map(prime, ps))
    floor = 2*(4*(2*b.bit_length()+6)-b % 4)*b+1
    assert min(ps) >= floor and gcd(n, 111546435) == 1
    assert strong(2, n) and pow(2, b, n) == 1
    for p in ps:
        assert p % (2*b) == 1 and p % 8 in (1, 7) and p % 3 == 1
        assert pow(p, 9, 19) == (1 if p % 8 == 1 else pow(n, 9, 19))
    for a in (19, 27):
        assert pow(a, n-1, n) != 1
        assert pow(a*pow(2, -16384, n), n-1, n) != 1
    print("全一数互反条件不足", b, ps, "公约数", gcd(ps[0]-1, ps[1]-1))
    for b, q in [(41, 13367), (59, 179951)]:
        p, rem = divmod((1 << b)-1, q)
        assert rem == 0 and all(map(prime, (p, q, b)))
        d = gcd(p-1, q-1)
        for a in (19, 27):
            count = sum(((p-1)//a**j).bit_length() for j in range(p.bit_length()))
            assert count > d and pow(a, d, p) != 1
            print("单标记容量矛盾", b, a, count, d)


def ranges():
    # 枚举的是必要形状。为给出上界，不要求中间的候选为素数。
    for b in (10007, 100043, 131267):
        r = (b-1)//2
        assert prime(b) and prime(r)
        if b == 131267:
            assert all(pow(2, b, 2*i*b+1) != 1 for k in range(1, 2*b.bit_length()+6)
                       for i in (4*k-b % 4, 4*k))
        y = b**3
        u = (y-1)//(4*b*r)
        count = sum((y-1)//(2*b*(1+2*r*i)) for i in range(1, u+1))
        assert count <= sum(u//i for i in range(1, u+1))
        print("必要形状的候选对", b, y, (y-1)//(2*b), count)


if __name__ == "__main__":
    carmichael()
    masks()
    ranges()
