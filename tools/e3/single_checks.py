"""独立检查 Single 的 s=0 分支。只用已知因子验证长幂失败，后继不取得该因子。"""

from math import gcd, isqrt


def rows(n, mod):
    s, r, a, q, pos = mod, n % mod, 0, 1, True
    m = mod**2
    probes = roots = 0
    residues = {k: {i*i % k for i in range(k)} for k in (64, 63, 65, 11, 17, 19)}
    for _ in range(2*mod.bit_length()+1):
        z = (r + (q if pos else -q)*n) % m
        for t in (z, z+m):
            probes += 1
            v = t if pos else abs(t-m)
            if r == 0:
                candidates = [v//q]
            else:
                delta = v*v + (-1 if pos else 1)*4*r*q*n
                if delta < 0 or any(delta % k not in squares for k, squares in residues.items()):
                    continue
                roots += 1
                y = isqrt(delta)
                if y*y != delta:
                    continue
                first, second = (v, y) if pos else (y, v)
                candidates = [(first+second)//2//q, max(0, first-second)//2//q]
            if any(1 < c < n and n % c == 0 for c in candidates):
                return True, probes, roots
        if r == 0:
            break
        s, r, a, q, pos = r, s % r, q, a+s//r*q, not pos
    return False, probes, roots


def scan():
    primes = [p for p in range(5, 65536, 2) if all(p % i for i in range(3, isqrt(p)+1, 2))]
    for h in range(82720, 83720, 2):
        p = next((p for p in primes if (2*pow(3, h, p)+1) % p == 0), None)
        if not p or p < 8192:
            continue
        n = 2*3**h+1
        b = n.bit_length()
        if b < 131072:
            continue
        d = 200
        r = h-d-1
        w = 2*3**r
        mod = 4*3**(r+1)
        assert n % 8 == 3 and (n+1)//4 % 2 == 1 and n < mod**3
        assert n-1 == w*3**(d+1)
        assert 3*(1 << (44+13*b.bit_length())) <= 3**(d+1)
        hit, probes, roots = rows(n, mod)
        if hit:
            continue
        width = 1+3*b//8
        R = 1 << (16384*((b+16385)//16384))
        inv = pow(R, -1, n)
        result = []
        for i in range(8):
            X = 8*((1 << width)+i)+3
            assert X % 64 // 8 == i
            a = X*inv % n
            if gcd(X, n) != 1 or pow(a, 12, p)*X % p == X % p:
                break
            assert pow(a, 12, n)*X % n != X
            y = pow(a % p, w, p)
            z = pow(y, 3**(d+1), p)
            if z == 1:
                break
            assert y != 1 and z == pow(a % p, n-1, p)
            result.append((a % p, y, z))
        if len(result) == 8:
            print("h、d、r、位长、因子、投影位长、候选数、开方数", h, d, r, b, p, w.bit_length(), probes, roots)
            print("八类的缩放底数、投影和回验余数", result)
            return
    raise AssertionError("未找到八类同一输入")


scan()
