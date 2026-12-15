"""核对指数门、两行余类筛和实际标记字。大输入用真因子证明每一轮非根。"""

from math import gcd, isqrt


def gate(m, k):
    return bool(m and k) and (k // gcd(m+1, k) % 2 == 0 or m // gcd(k-1, m) % 2 == 0)


def proper(n, d):
    return 1 < d < n and n % d == 0


def row_hits(n, f):
    # 首行正号、末行负号。直接验证整数平方，略去不改变命中的固定小模预过滤。
    for v in ((1+n) % (f*f), (1+n) % (f*f)+f*f):
        d = v*v-4*n
        if d >= 0 and isqrt(d)**2 == d:
            if any(proper(n, (v+i*isqrt(d))//2) for i in (1, -1)):
                return True
    z = -f*n % (f*f)
    return any(proper(n, abs(s-f*f)//f) for s in (z, z+f*f))


def small():
    counts = [0, 0]
    for m in range(1, 161):
        for k in range(1, 401):
            n = (1 << (m+k))+(1 << m)+1
            if gate(m, k):
                first = k // gcd(m+1, k) % 2 == 0
                g = gcd(m+1, k) if first else gcd(k-1, m)
                assert proper(n, (1 << g)+1)
                counts[int(not first)] += 1
    for u in range(4, 321):
        n = (1 << (3*u))+(2 << u)+1
        assert not row_hits(n, 2 << u)
        if u % 2 == 0:
            assert not gate(u+1, 2*u-1)
    print("小参数门命中", counts, "余类筛未命中", 317)


def large():
    k = 16384
    primes = [p for p in range(3, 100001, 2)
              if all(p % d for d in range(3, isqrt(p)+1, 2))]
    for u in range(43692, 46000, 2):
        p = next((q for q in primes if (pow(2, 3*u, q)+pow(2, u+1, q)+1) % q == 0), None)
        if not p or p <= 8190:
            continue
        n = (1 << (3*u))+(2 << u)+1
        b = n.bit_length()
        d = 43+13*b.bit_length()
        m, gap = u+1, 2*u-1
        assert b >= 131072 and 3*d+2 <= m and 2*m <= gap+3*d
        assert 2*gap+7*d+2 <= 5*m and gap != 2*m+2 and proper(n, p)
        assert not gate(m, gap) and not row_hits(n, 2 << u)
        w = 1+3*b//8
        cols = (b+k+1)//k
        radix = 1 << (k*cols)
        inv = pow(radix, -1, n)
        samples = []
        for i in (0, 1, (1 << w)-1):
            x = 8*((1 << w)+i)+3
            a = x*inv % n
            if gcd(x, n) != 1 or gcd(a, n) != 1:
                break
            if pow(a, 12, p)*x % p == x % p:
                break
            assert pow(a, 12, n)*x % n != x
            y = pow(a % p, (n-1) >> (d+1), p)
            start = y
            for _ in range(d):
                if y in (1, p-1):
                    break
                y = y*y % p
            if y in (1, p-1):
                break
            assert y*y % p == pow(a % p, n-1, p) != 1
            samples.append((a % p, start, y, y*y % p))
        if len(samples) == 3:
            fee = (12*k+8)*cols**2 + 4*cols
            print("指数参数、因子、位长、字宽、丢层、列数", u, p, b, w, d, cols)
            print("模因子的底数、投影、末轮、总幂", samples)
            print("单平方、投影后段、逐次平方", fee, (u-d)*(fee+1), d*fee)
            return
    raise AssertionError("指定搜索窗口内没有找到三字样本")


small()
large()
