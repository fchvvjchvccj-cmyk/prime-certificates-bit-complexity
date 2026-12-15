"""第二十四轮。有限域、射影证书、短种子及按块取位的独立回归。"""
from collections import Counter
from math import gcd, isqrt
from fractions import Fraction


def prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p) + 1))


def mul(x, y, p):
    a, b = x
    c, e = y
    return (a*c + 3*b*e) % p, (a*e + b*c) % p


def power(x, m, p):
    v = (1, 0)
    while m:
        if m & 1:
            v = mul(v, x, p)
        x = mul(x, x, p)
        m >>= 1
    return v


def norm(x, n):
    a, b = x
    return (a*a - 3*b*b) % n


def rho(x, p):
    a, b = x
    j = pow(norm(x, p), -1, p)
    return (a*a+3*b*b)*j % p, 2*a*b*j % p


def trace(x, i, n):
    a, b = 2, x
    for t in bin(i)[2:]:
        u = (a*b-x) % n
        if t == '1':
            a, b = u, (b*b-2) % n
        else:
            a, b = (a*a-2) % n, u
    return a


def scalar(x, d, p):
    t = -trace(x, d, p)
    return (t**3 + t*t - 2*t - 1) % p == 0


def end(x, d, n):
    c, e = power(x, d, n)
    t, q = c*c % n, e*e % n
    f = (t**3+63*t*t*q+315*t*q*q+189*q**3) % n
    y, z = 2*(t+3*q), t-3*q
    assert (f-y**3+y*y*z+2*y*z*z-z**3) % n == 0
    assert z % n == pow(norm(x, n), d, n)
    return f == 0, z % n != 0


def split(p):
    s, k, m = 0, 0, p+1
    while m % 2 == 0:
        m //= 2
        s += 1
    while m % 7 == 0:
        m //= 7
        k += 1
    return s, k, m


def audit(p):
    s, k, m = split(p)
    L = (p+1)//m
    d = L//14
    b = p.bit_length()
    assert p % 24 == 7 and s >= 3 and k and gcd(14, m) == 1
    assert pow(p-2, (p-1)//2, p) == p-1
    fibers = Counter()
    short = 1 << ((9*b + 15)//16)
    hits = 0
    for u in range(p+1):
        x = (u, 1) if u < p else (1, 0)
        v = rho(x, p)
        assert power(v, (p+1)//2, p) == (pow(norm(x, p), p//2, p), 0)
        h = mul((1, 1), mul(x, x, p), p)
        if u < p:
            assert h == ((u*u+6*u+3) % p, (u*u+2*u+3) % p)
        assert (norm(h, p)+2*norm(x, p)**2) % p == 0
        pair = power(h, m, p)
        r = rho(pair, p)
        assert r == power(mul(rho((1, 1), p), mul(v, v, p), p), m, p)
        assert power(r, L//2, p) == (p-1, 0)
        exact = power(r, L//7, p) != (1, 0)
        c, e = pair
        w = c*pow(e, -1, p) % p
        X, Z = 2*r[0] % p, 2*r[1] % p
        assert (X*X-3*Z*Z-4) % p == 0
        assert end(pair, d, p) == end((w, 1), d, p) == (exact, True)
        assert scalar(X, d, p) == exact
        fibers[w] += 1
        if exact:
            hits += u < short
    assert set(fibers.values()) == {2*m} and len(fibers) == L//2
    roots = sum(end((w, 1), d, p)[0] for w in range(p))
    assert roots == 6*d
    count = 2*m*roots
    assert count*7 == 6*(p+1)
    infinity = int(exact)
    return p, s, k, m, roots, count, count-infinity, infinity, 2**b, hits, short


def bad():
    assert 139 % 24 == 19 and pow(-2, 69, 139) == 1
    assert power(rho((1, 1), 139), 70, 139) == (1, 0)
    assert end((0, 0), 4, 559) == (True, False)
    # 每一素因子上同时退化，但初始范数模立方数仍非零。
    assert norm((5, 0), 125) != 0 and end((5, 0), 4, 125) == (True, False)
    # 分母为零的单参数在特征大于三时不能通过。
    for q in range(5, 200):
        if prime(q):
            for w in range(q):
                if not norm((w, 1), q):
                    assert all(not end((w, 1), d, q)[0] for d in (1, 2, 7, 14))
    # 选定 56 阶入口，先核验输入条件，再走门与大模数终检。
    for n in range(55, 1691+1, 56):
        if n % 3 != 1:
            continue
        for w in range(n):
            if end((w, 1), 4, n)[0]:
                assert prime(n)
    for n in [1651, 13201, 97, 14299]:
        print("边界", n, prime(n), split(n), "入口", n % 24 == 7 and (n+1) % 7 == 0)
    # 不能以某一个素因子的局部接受替代全称。
    p, q = 223, 5
    assert prime(p) and prime(q)
    w = next(i for i in range(p) if end((i, 1), 4, p)[0])
    assert end((q*w, q), 4, p*q) == (True, True) and (q+1) % 56 and (q-1) % 56


def clock(b, R):
    N = (b+16385)//16384
    W = (9*16384+3)*N+1
    A = b+1+W-1+25
    r = (9*b+15)//16
    j = (r+R-1)//R
    T = (4*W+2*(R-1))*j
    print("只取位", b, R, j, A+T, "比值", float(Fraction(A+T, b*b)),
          "6/7下剩余", (12*b*b)//35-A-T, "原最大趟", 288*N)


if __name__ == '__main__':
    bad()
    print("p s k m 根数 射影成功 仿射成功 无穷成功 字空间 短字成功 短字空间")
    for p in range(7, 15000, 24):
        if (p+1) % 7 == 0 and prime(p):
            print(*audit(p))
    for b in (131072, 2**21, 2**30):
        upper = (2*b*b + 24*b)//3
        t = 2*upper
        depth = (2*b+48)//3
        loss = (upper*(t+1)-1).bit_length()
        print("受限界", b, depth, loss, b-depth-loss+1)
    for b in (2**21, 2**30):
        N = (b+16385)//16384
        W = 147459*N+1
        r = (9*b+15)//16
        A = b+W+25+2*r
        print("融合", b, N, r, A, "验证上界", b+W+r+14+288*N*4*W,
              "6/7均趟严格上限", (12*b*b-35*A-1)//(35*4*W))
        for R in (1, 64, 128, 256):
            clock(b, R)
