"""有效阶、双模数证据与反例。有限回归全部在云端运行。"""
from math import gcd, isqrt
import cubic_gate as cg


def phi(n):
    return n*n+n+1


def orient(n):
    cg.n = n
    for t in range(min(100, n)):
        if cg.oriented(t):
            return t
    return None


def pair(n, h, z):
    m = phi(n)
    assert h >= 2 and h & (h-1) == 0 and n > 1 and n <= h*(h-1)**2
    assert isqrt(n)**2 != n and orient(n) is not None
    assert pow(z, n*h//2, m) == m-1
    assert gcd(pow(z, h, m)-1, m) == 1


def find_pair():
    # 不分解 N，也不把素性筛作为证据。
    for k in (18, 40, 72):
        h = 2**k
        for j in range(200000):
            n = h*((h-1)**2-j)-1
            if n % 3 != 2 or pow(2, n-1, n) != 1:
                continue
            m = phi(n)
            if pow(2, m-1, m) != 1:
                continue
            for base in range(2, 25):
                z = pow(base, (n+1)//h, m)
                if pow(z, n*h//2, m) == m-1 and gcd(pow(z, h, m)-1, m) == 1:
                    pair(n, h, z)
                    print("pair bits,k,j,base,t,Nbits", n.bit_length(), k, j, base,
                          cg.t, m.bit_length())
                    break
            else:
                continue
            break
        else:
            raise AssertionError(k)


def edge_cases():
    # 同步轨道的整数界能取等，且平方例可在实际环中抬升。
    for p in (5, 7, 11, 13, 17, 101):
        d = phi(p)
        n = p*(2*d+1)
        assert phi(n) % d == 0 and n % d == p and isqrt(n)**2 != n
        assert phi(n//(2*d+1)) == d
        cg.n = p*p
        for t in range(p):
            cg.t = t
            if (t*t+3*t+9) % p == 0:
                continue
            if any((a**3-t*a*a-(t+3)*a-1) % p == 0 for a in range(p)):
                continue
            for c in range(p):
                u = cg.power(cg.seed(c), p)
                if cg.power(u, p*p) != cg.sig(u) or cg.power(u, d) != cg.ONE:
                    continue
                for l in range(2, d+1):
                    if d % l == 0 and cg.prime_small(l):
                        x, y, z = cg.power(u, d//l)
                        if cg.norm((x-1, y, z)) % p == 0:
                            break
                else:
                    print("square lift", p, t, c, d)
                    break
            else:
                continue
            break
        else:
            raise AssertionError(p)


def check_small():
    cases = 0
    seen = set()
    for p in range(2, 240):
        if not cg.prime_small(p):
            continue
        for q in range(2, 380):
            n = p*q
            for a in (1, n, n*n):
                d = gcd(phi(n), p-a)
                if isqrt(n)**2 == n:
                    continue
                assert 4*d**3 < 7*n*n
                if n % 2:
                    assert 36*d**3 < 13*n*n
                if d > 1:
                    cases += 1
                    if q % p == 0 and n % 2 and "repeat" not in seen:
                        print("repeated", n, p, q, d)
                        seen.add("repeat")
    print("nontrivial orbit checks", cases)
    for p in (2, 3, 5, 7, 101, 103):
        n, d = p*p, phi(p)
        assert phi(n) % d == 0 and (n*n-p) % d == 0 and 4*d**3 >= 7*n*n
    for n in (1537, 29*29, 49, 9):
        print("excluded", n, "square", isqrt(n)**2 == n, "orientation", orient(n))


def overlap():
    for n in range(7, 600):
        if phi(n) % 49 or not cg.prime_small(n):
            continue
        t = orient(n)
        assert t is not None
        for c in range(n):
            w = cg.seed(c)
            if cg.power(w, phi(n)//7) == cg.ONE:
                continue
            assert cg.power(w, 7) != cg.ONE
            print("F and C overlap", n, t, c, 7, phi(n)//7)
            return
    raise AssertionError


def composite_block():
    # 构造阶段允许知道分解，核验函数没有接收余因子分解。
    for n in range(1001, 200000, 6):
        if not cg.prime_small(n):
            continue
        for f in (7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103):
            if phi(n) % f or 3*f**5 >= 4*n*n:
                continue
            m = phi(n)//f
            h = (m-1) & -(m-1)
            if h < 4 or 36*(f*(3*h+1))**3 < 13*n*n:
                continue
            r = next((v for v in range(3*h+1, isqrt(m)+1, 3*h) if m % v == 0 and
                      cg.prime_small(v) and cg.prime_small(m//v)), None)
            if not r:
                continue
            s = m//r
            if r == s or (s-1) % h:
                continue
            def local(l):
                for a in range(2, l):
                    x = pow(a, (l-1)//h, l)
                    if pow(x, h//2, l) == l-1:
                        return x
                raise AssertionError
            a, b = local(r), local(s)
            z = a+r*((b-a)*pow(r, -1, s) % s)
            t = orient(n)
            if t is None:
                continue
            for c in range(20):
                if partial(n, t, c, f, h, z):
                    print("block n,t,c,F,H,z,r,s", n, t, c, f, h, z, r, s)
                    return
    print("no composite block in sample")


def partial(n, t, c, f, h, z):
    assert n % 2 and n % 3 == 2 and isqrt(n)**2 != n
    assert cg.prime_small(f) and phi(n) % f == 0 and h >= 2 and h & (h-1) == 0
    m = phi(n)//f
    assert pow(z, h//2, m) == m-1 and 36*(f*(3*h+1))**3 >= 13*n*n
    cg.n = n
    assert cg.oriented(t)
    w = cg.seed(c)
    if cg.norm(w) != 1 or cg.power(w, n) != cg.sig(w):
        return False
    for j in (m, f):
        x, y, u = cg.power(w, j)
        if gcd(cg.norm((x-1, y, u)), n) != 1:
            return False
    return True

if __name__ == "__main__":
    check_small()
    edge_cases()
    overlap()
    composite_block()
    find_pair()
