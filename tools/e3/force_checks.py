"""逐因子检查阶、强 Lucas 条件与弱化反例。所有搜索均可从本文件独立重做。"""
from math import gcd, prod, isqrt, lcm


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))


def valuation(n):
    return (n & -n).bit_length()-1


def public(n):
    b = n.bit_length()
    return [r for r in range(2, (b-1).bit_length()**3+1) if (n-1) % r == 0 and prime(r)]


def passes(n, w, factors):
    order = prod(factors)
    return pow(w, order, n) == 1 and all(gcd(pow(w, order//r, n)-1, n) == 1 for r in factors)


def combine(residues, ps):
    n = prod(ps)
    return sum(x*(n//p)*pow(n//p, -1, p) for x, p in zip(residues, ps)) % n


def find_carmichael():
    for t in range(3, 34, 2):
        for u in range(t+2, 46, 2):
            if gcd(t, u) != 1:
                continue
            for k in range(1, 180000, 2):
                if (1+u+2*k*u) % t or (1+t+2*k*t) % u:
                    continue
                ps = [2*a*k+1 for a in (1, t, u)]
                if all(map(prime, ps)) and all(2*k % r == 0 for r in public(prod(ps))):
                    return ps
    raise AssertionError("搜索范围内没有找到")


def luc(n, p, q, d):
    a, b = 0, 1
    for i in bin(d)[2:]:
        x = a*(2*b-p*a) % n
        y = (b*b-q*a*a) % n
        a, b = (x, y) if i == "0" else (y, (p*y-q*x) % n)
    return a, (2*b-p*a) % n


def strong(n, p, q, sign):
    d = n-sign
    j = valuation(d)
    z = d >> j
    return luc(n, p, q, z)[0] == 0 or any(luc(n, p, q, z << i)[1] == 0 for i in range(j))


def checks():
    ps = find_carmichael()
    n = prod(ps)
    assert n == 4525783922251 and (n-1) % lcm(*(p-1 for p in ps)) == 0
    rs = public(n)
    w = combine([next(x for x in range(2, p) if passes(p, x, rs)) for p in ps], ps)
    assert passes(n, w, rs) and valuation(n-1) == 1
    print("奇数个素因子的 Carmichael", ps, n, rs, w)
    ps = [7, 13, 19]
    n = prod(ps)
    assert n == 1729 and (n-1) % lcm(*(p-1 for p in ps)) == 0
    assert [valuation(p-1) for p in ps] == [1, 2, 1] and valuation(n-1) == 6
    assert not any(pow(x, 32, n) == n-1 for x in range(n))
    assert any(passes(n, x, public(n)) for x in range(n))
    n = 17**3
    assert public(n) == [2]
    w = next(x for x in range(2, n) if pow(x, 8, n) == n-1)
    assert valuation(n-1) == 4 and passes(n, n-1, public(n))
    print("重因子", n, w)
    n, w = 385, combine([3, 1, 1], [7, 5, 11])
    assert public(n) == [2, 3] and pow(w, 6, n) == 1
    diff = (pow(w, 2, n)-1)*(pow(w, 3, n)-1) % n
    assert diff != 0 and gcd(diff, n) == 55 and not passes(n, w, public(n))
    print("降阶积非零", n, w, diff, gcd(diff, n))
    for p, q, target in [(9, -5, [-1, 1]), (10, 3, [1, 1])]:
        d = p*p-4*q
        assert gcd(2*p*q*d, 91) == 1
        signs = [1 if pow(d, (r-1)//2, r) == 1 else -1 for r in (7, 13)]
        assert signs == target and strong(91, p, q, prod(signs))
        print("强 Lucas", 91, p, q, signs, luc(91, p, q, 91-prod(signs)))
    for n in range(3, 600, 2):
        rs = public(n)
        ps = [p for p in range(3, n+1, 2) if n % p == 0 and prime(p)]
        assert any(passes(n, x, rs) for x in range(n)) == all((p-1) % prod(rs) == 0 for p in ps)
        t = valuation(n-1)
        assert any(pow(x, 1 << (t-1), n) == n-1 for x in range(n)) == all(
            valuation(p-1) >= t for p in ps)
    for n in range(2, 512):
        f = n*n+n+1
        for p in range(2, n+1):
            if n % p or not prime(p):
                continue
            for a in (1, n, n*n):
                m = gcd(f, p-a)
                assert (p-1) % m == 0 or (p*p+p+1) % m == 0


if __name__ == "__main__":
    checks()
