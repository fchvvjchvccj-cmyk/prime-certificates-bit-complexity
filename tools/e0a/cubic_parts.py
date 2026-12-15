"""云端回归。分块与制证均不读取 C 的分解。枚举和真值检查在生成器外进行。"""
from math import gcd, lcm, prod, isqrt
from itertools import product
import cubic_gate as cg


def phi(x):
    return x*x+x+1


def odd(x):
    assert x > 0
    return x//(x & -x)


def blocks(n, C, a, E, J, phases=False):
    assert C > 1 and phi(n) % C == 0 and C % 3 and E % 2
    z = pow(a, E, C)
    roots = (1, n % C, n*n % C) if phases else (1,)
    rows = []
    for j in range(1, J+1):
        for i, v in enumerate(roots):
            m = gcd(C, z+v)
            if m > 1:
                rows.append((j, i, m, 3*2**j+1))
        if j < J:
            z = z*z % C
    assert C % prod(row[2] for row in rows) == 0
    return rows


def positive(n, D):
    return phi(n//(2*D+1)) < D


def drop(w, m):
    x, y, z = cg.power(w, m)
    return cg.norm((x-1, y, z))


def certify(n, F, rows, t, c=None):
    # F 仅取 1 或已单独核验的素数。重算整条见证的有效块。
    assert n > 1 and n % 2 and isqrt(n)**2 != n
    N = phi(n)
    assert N % F == 0 and (F == 1 or cg.prime_small(F))
    assert (N//F) % prod(row[2] for row in rows) == 0
    cg.n, cg.t = n, t
    if gcd(t*t+3*t+9, n) != 1:
        return None
    if c is not None and gcd(cg.norm((c, 1, 0)), n) != 1:
        return None
    w = cg.X if c is None else cg.seed(c)
    if cg.norm(w) != 1 or cg.power(w, n) != cg.sig(w):
        return None
    left = drop(w, N//F) if F > 1 else 1
    if gcd(left, n) != 1:
        return None
    passed = []
    for j, i, m, b in rows:
        d = drop(w, N//m)
        if gcd(d, n) == 1:
            passed.append((j, i, m, b, d))
    D = F*prod(r[3] for r in passed)
    return D, positive(n, D), passed, left


def policies(n, C):
    return [("one", 1), ("C-1", odd(C-1)), ("n-1", odd(n-1)),
            ("n+1", odd(n+1)), ("smooth", odd(lcm(*range(1, 17)))),
            ("N-1", odd(n+1)*odd(n)), ("three", 3)]


def regression():
    n, F = 1979, 13
    C = phi(n)//F
    rows = blocks(n, C, 10, 1, 3)
    ans = certify(n, F, rows, 2, 0)
    assert ans and ans[1] and ans[0] == 325
    print("1979", C, rows, ans)
    for key, E in policies(n, C):
        rows = blocks(n, C, 10, E, 8)
        print("strategy", key, E, rows, certify(n, F, rows, 2, 0)[:2])
    print("phases", blocks(n, C, 10, 1, 8, True))


def find_pair():
    # 只用 n、F=1、固定小底数，先制证再核对真值。
    for n in range(1001, 50000, 6):
        N = phi(n)
        if isqrt(n)**2 == n:
            continue
        for a in range(2, 18):
            rows = blocks(n, N, a, 1, 8, True)
            if len(rows) < 2 or not positive(n, prod(r[3] for r in rows)):
                continue
            raw = blocks(n, N, a, 1, 8)
            if positive(n, prod(r[3] for r in raw)) or any(positive(n, r[3]) for r in rows):
                continue
            for t in range(16):
                result = certify(n, 1, rows, t)
                if result and result[1] and len({v[0] for v in result[2]}) > 1:
                    assert cg.prime_small(n)
                    print("split only", n, a, t, raw, result)
                    return n, a, t
    raise AssertionError("no example")


def overlap():
    tests = 0
    for C in range(2, 161):
        for k in range(1, C+1):
            if C % k:
                continue
            for u in range(2, C+1):
                if C % u or k % u == 0:
                    continue
                for v in range(2, C//u+1):
                    if C % (u*v) or k % v == 0:
                        continue
                    assert (C//k) % ((u//gcd(u, k))*(v//gcd(v, k))) == 0
                    tests += 1
    print("overlap", tests)
    # 不检查重复块的乘积整除会错误判素。寻找同一 p 上的实例。
    for n in range(9, 5000, 2):
        if cg.prime_small(n) or isqrt(n)**2 == n:
            continue
        for p in range(3, isqrt(n)+1):
            if n % p or not cg.prime_small(p):
                continue
            for d in range(7, 201, 6):
                if phi(n) % d or not cg.prime_small(d) or phi(n) % (d*d) == 0:
                    continue
                if p % d in (1, n % d, n*n % d) and positive(n, d*d):
                    print("illegal repeat", n, p, d)
                    return
    raise AssertionError


def compare():
    # 比较各指数在相同输入和相同底数窗口的发现、过界、降阶三个阶段。
    n, F = 1979, 13
    C = phi(n)//F
    for key, E in policies(n, C):
        out = [0]*5
        for a in range(1, 257):
            if gcd(a, C) != 1:
                continue
            out[0] += 1
            raw = blocks(n, C, a, E, 8)
            out[1] += bool(raw)
            out[2] += positive(n, F*prod(v[3] for v in raw))
            out[3] += certify(n, F, raw, 2, 0)[1]
            out[4] += certify(n, F, blocks(n, C, a, E, 8, True), 2, 0)[1]
        print("policy", key, E, out)


def density():
    # 独立穷举小素数的单位群，核对精确计数、三相分解和互素。
    trials = 0
    for r in range(7, 180, 6):
        if not cg.prime_small(r):
            continue
        n = next(n for n in range(2, r) if phi(n) % r == 0)
        for E in (1, 3, 5, 9, 15, 45, odd(r-1)):
            counts = [0]*9
            for a in range(1, r):
                for j, _, _, _ in blocks(n, r, a, E, 8):
                    counts[j] += 1
                assert [(j, m) for j, _, m, _ in blocks(n, r, a, E, 8, True)] == [
                    (j, m) for j, _, m, _ in blocks(n, r, a, 3*E, 8)]
            for j in range(1, 9):
                expected = 0 if (r-1) % (2**j) else 2**(j-1)*gcd(E, r-1)
                assert counts[j] == expected
                trials += 1
    print("density", trials)
    both = total = 0
    for a in range(91):
        if gcd(a, 91) == 1:
            total += 1
            rows = blocks(9, 91, a, 3, 2)
            both += len(rows) == 2 and rows[0][2] == 7
    assert 4*both == total
    print("joint discovery", both, total)
    for n in range(2, 150):
        if phi(n) % 3:
            for a in range(1, 21):
                for j in range(1, 6):
                    m = gcd(phi(n), pow(a, 3*2**(j-1), phi(n))+1)
                    assert m == prod(row[2] for row in blocks(n, phi(n), a, 1, j, True)
                                     if row[0] == j)
    for n in range(2, 500):
        for r in range(2, 500):
            if phi(n) % r:
                continue
            assert r % n != 1 or r == phi(n)
            assert n < 5 or (r+1) % n
            if phi(r) % n == 0:
                assert n*n+r*r+n+r+1 == 5*n*r


def composite():
    # 只在成功后检查取出的块是否为合数。
    for n in range(101, 40000, 6):
        if isqrt(n)**2 == n:
            continue
        for a in range(2, 20):
            rows = blocks(n, phi(n), a, 45045, 7, True)
            if len(rows) < 2 or not positive(n, prod(r[3] for r in rows)):
                continue
            for t in range(6):
                v = certify(n, 1, rows, t)
                if not v:
                    continue
                D, win, good, _ = v
                if win and len(good) > 1 and any(not cg.prime_small(m) and
                        not positive(n, D//b) for j, i, m, b, _ in good):
                    print("composite required", n, a, t, good, D)
                    assert cg.prime_small(n)
                    return
                break
    raise AssertionError


def wrong_root():
    # 枚举两个不同素因子上的局部阶。错误合并后会过门。
    for n in range(15, 10000, 2):
        for p in range(3, isqrt(n)+1, 2):
            if n % p or not cg.prime_small(p):
                continue
            q = n//p
            if q == p or not cg.prime_small(q):
                continue
            for i, j in product(range(3), repeat=2):
                u, v = gcd(phi(n), p-n**i), gcd(phi(n), q-n**j)
                if u > 1 and v > 1 and gcd(u, v) == 1 and positive(n, u*v):
                    assert all(p % (u*v) != n**k % (u*v) for k in range(3))
                    print("wrong root", n, p, q, i, j, u, v)
                    return
    raise AssertionError


if __name__ == "__main__":
    regression()
    find_pair()
    overlap()
    wrong_root()
    density()
    compare()
    composite()
