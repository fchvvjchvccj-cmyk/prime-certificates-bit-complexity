"""对照间距筛的位状态和整数条件，并检查奇偶间距样例。"""
from math import isqrt


def prime(n):
    return n > 1 and all(n % i for i in range(2, isqrt(n)+1))


def valid(n, u):
    d = n-u
    return d > u and d & (d-1) == 0 and d.bit_length() % 2 == 1


def step(state, a, b):
    # 0 和 1 分别等待偶位、奇位，2 表示已读到最高位，3 表示失败。
    if state < 2:
        if a == b:
            return 1-state
        return 2 if state == 0 and a else 3
    return 2 if state == 2 and not (a or b) else 3


def scan(n, f, u, width):
    x = y = z = 0
    for _ in range(width):
        x = step(x, n & 1, u & 1)
        y = step(y, f & 1, 0)
        z = step(z, u & 1, 0)
        n, f, u = n >> 1, f >> 1, u >> 1
    assert n == f == u == 0
    return x == y == 2 and z != 2


def parts(n):
    f = (n-1) & -(n-1)
    return f, (n-1)//f


def exhaustive():
    hits = top = 0
    for n in range(3, 2**17, 2):
        f, u = parts(n)
        b = n.bit_length()
        hit = scan(n, f, u, b+3)
        assert hit == (valid(n, u) and valid(f, 0) and not valid(u, 0))
        if hit:
            assert not prime(n)
            hits += 1
        if b >= 16 and n == u + 2**(b-1):
            k = f.bit_length()-1
            w = 1+3*b//8
            assert (b-1+k)**2 <= n
            assert pow(2**w, b-1+k, n) == 1
            top += 1
    assert prime(65537) and parts(65537) == (65536, 1)
    assert not scan(65537, 65536, 1, 17)
    print("小奇数", 65535, "间距筛命中", hits, "全零字规则命中", top)


def example(k, p):
    f = 2**k
    n = (f**p-1)//(f-1)
    b = n.bit_length()
    w = 1+3*b//8
    assert prime(p) and p > k and (p-1) % 30 == 0
    assert parts(n) == (f, n-f**(p-1))
    assert (n-1) % (k*p) == 0
    assert all(n % q for q in range(2, 98) if prime(q))
    # 用已知的二幂周期核对全零字。此处未运行逐位全宽模幂。
    assert pow(2, k*p, n) == 1 and w*(n-1) % (k*p) == 0
    assert n == (n-1)//f+2**(b-1)
    assert b >= 27528 and 8*k <= b
    hit = scan(n, f, (n-1)//f, b+1)
    assert hit == (k % 2 == 0)
    print("间距", k, "项数", p, "位数", b, "间距筛命中", hit,
          "首商下标下界", 11*(b-1)//15, "奇商下标下界", b-1-k)


if __name__ == "__main__":
    exhaustive()
    for gap in (15, 16, 17, 120):
        example(gap, 2161)
