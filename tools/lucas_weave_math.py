"""整模独立核对。筛只用于寻找候选，最终使用单迹判据。"""
from math import gcd, isqrt, lcm
from sys import argv

from lucas_ray_math import dickson
from lucas_span_math import companion
from lucas_span_real import Ring, jacobi, prime
from lucas_span_check import field


def joint(x, b, m, n):
    # 同时取得 D 和带权 F。每个二进位的四个积有共同右因子。
    x, b = x % n, b % n
    u, v, w, y = 2 % n, 0, x, b
    for bit in bin(m)[2:]:
        c = w if bit == "1" else u
        if bit == "1":
            u, v, w, y = c*u-x, c*v+b, c*w-2, c*y
        else:
            u, v, w, y = c*u-2, c*v, c*w-x, c*y-b
        u, v, w, y = (a % n for a in (u, v, w, y))
    return u, v


def weave():
    count = 0
    for n in range(2, 65):
        for x in range(n):
            for m in range(41):
                f = companion(x, m, n)
                d = dickson(x, m, n)
                assert joint(x, 1, m, n) == (d, f)
                assert joint(x, x*x-4, m, n) == (d, (x*x-4)*f % n)
                count += 2
    for j in (2, 4, 5, 8, 14, 20, 32, 98):
        h = 6**j
        n = h**4+h*h-1
        t = -pow(13, -1, n) % n
        for start in (1, 6, h+1, h*h, h*h+1):
            x = dickson(t, start, n)
            y = (26*dickson(t, start+1, n)+x) % n
            assert (y*y-675*(4-x*x)) % n == 0
            i = start
            for length in (1, 3, 8, j, 2*j+1):
                x, y = joint(x, y, 6**length, n)
                i *= 6**length
                assert x == dickson(t, i, n)
                assert y == (26*dickson(t, i+1, n)+x) % n
                count += 1
    print("联合与接续", count)
    projected()


def projected():
    # 实子环只乘两路相邻迹。完整原环独立复核平方零余差，不能擅自消去。
    cases = passed = 0
    for m in (1, 3, 9, 27):
        p = next(q for q in range(3*m+1, 3000, 3*m) if prime(q))
        for n in (5, 11, 17, 25, 35, 49, 77, 121, 125, 143, 899, 5459, 294409):
            if n % p == 0:
                continue
            ring = Ring(m, n)
            for h in (1, 3, 9):
                if m % h:
                    continue
                raw = [1]+[0]*(3*m-1)
                z = jacobi(p, m)
                step = pow(4, m//h, 3*m)
                assert len({pow(step, i, 3*m) for i in range(h)}) == h
                for i in range(h):
                    raw = ring.full(ring.fold(raw), ring.autom(z, pow(step, i, 3*m)))+[0]*m
                a, b, s, t = (ring.autom(raw, k) for k in (1, -1, n, -n))
                l = pow(p, h, n)
                assert ring.full(a, b) == ring.full(s, t) == [l]+[0]*(2*m-1)
                x = ring.trace(raw)
                u, v, c = ring.plus((2, ring.one)), x, 1
                for digit in bin(n)[2:]:
                    mid = ring.plus((1, ring.mul(u, v)), (-c, x))
                    if digit == "0":
                        u, v = ring.plus((1, ring.mul(u, u)), (-2*c, ring.one)), mid
                        c = c*c % n
                    else:
                        u, v = mid, ring.plus((1, ring.mul(v, v)), (-2*c*l, ring.one))
                        c = c*c*l % n
                aa, bb = ring.power(a, n), ring.power(b, n)
                assert ring.lift(u) == ring.plus((1, aa), (1, bb))
                assert ring.lift(v) == ring.plus((1, ring.full(a, aa)), (1, ring.full(b, bb)))
                ok = (c == l and ring.lift(u) == ring.plus((1, s), (1, t)) and
                      ring.lift(v) == ring.plus((1, ring.full(a, s)), (1, ring.full(b, t))))
                if ok:
                    e = ring.plus((1, aa), (-1, s))
                    assert not any(ring.full(e, e))
                if prime(n):
                    assert ok and aa == s
                cases += 1
                passed += ok
    n, a, b = 125, 26, 101
    assert a*b % n == 1 and (a+b) % n == 2 and (a*a+b*b) % n == 2
    assert dickson(2, n, n) == dickson(2, n+1, n) == 2
    assert pow(a, n, n) == 1 != a and (1-a)**2 % n == 0
    print("实子环范数投影、双迹通过、重数反例", cases, passed, n)


def directions():
    # 两个余类相容当且仅当方向参数模周期的最大公因子相同。
    assert 77 == 7*11 and all(q % 4 == 3 for q in (7, 11))
    assert 77 % 4 == 1
    # 在商环标准基上约化单项式。四次用 x²+1，其余用素数分圆式。
    def monomial(q, d, e):
        k = e % d
        if d == 4:
            return tuple((1 if k < 2 else q-1) if i == k % 2 else 0 for i in range(2))
        return tuple(q-1 if k == d-1 else int(i == k) for i in range(d-1))
    for q in (7, 11):
        assert monomial(q, 4, q) != monomial(q, 4, 77)
        assert monomial(q, 4, 77) == monomial(q, 4, 1)
    for q in (29, 31):
        u = [j for j in range(6) if (pow(899, j, 5)-q) % 5 == 0]
        v = [j for j in range(6) if (pow(899, j, 7)-q) % 7 == 0]
        assert u and v and not (set(u) & set(v))
        for j in range(7):
            assert (monomial(q, 5, 899**j) == monomial(q, 5, q)) == (j % 6 in u)
            assert (monomial(q, 7, 899**j) == monomial(q, 7, q)) == (j % 6 in v)
            assert (pow(899, j, 35) == 1) == (j % 6 == 0)
        print("方向", q, u, v)
    assert (dickson(7, 5, 125), dickson(7, 6, 125)) == (2, 57)
    assert Ring(1, 143).probe(7, jacobi(7, 1))[:2] == (True, False)
    assert 53*103 == 5459 and dickson(8190, 1365, 5459) == 0 != 8190 % 5459
    assert dickson(8190, 341, 1365) == 0
    ct = 0
    for a in range(1, 18):
        for b in range(1, 18):
            rows = {(i % a, i % b) for i in range(lcm(a, b))}
            assert rows == {(u, v) for u in range(a) for v in range(b)
                            if (u-v) % gcd(a, b) == 0}
            ct += 1
    print("五项负对照及双周期", ct)
    fibers()


def fibers():
    # 第八个参数的所有真字段。沿步长 6 递推，逐项独立检查单迹等式。
    h = 6**8
    n = h**4+h*h-1
    t = -pow(13, -1, n) % n
    w, r, good = field(8, (0, 0), n)
    assert good and dickson(t, n+1, n) == 2
    assert n+1 == h*h*353*1697*4709377
    assert all(dickson(t, (n+1)//p, n) != 2 for p in (2, 3, 353, 1697, 4709377))
    a, x, y = dickson(w, 6, n), dickson(w, 5, n), w
    words = set()
    hist = {e: {} for e in (2, 6, 12, 36, 216, 1296)}
    for _ in range(r):
        assert y not in words and dickson(y, r, n) == 1
        words.add(y)
        for e, row in hist.items():
            f = dickson(y, e, n)
            row[f] = row.get(f, 0)+1
        x, y = y, (a*y-x) % n
    assert y == w
    for e, row in hist.items():
        assert len(row)*e == r and set(row.values()) == {e}
    print("实际字段", n, t, w, len(words), {e: len(row) for e, row in hist.items()})


def exclude(limit):
    p, a, hits = 4, 9, []
    for j in range(2, limit+1):
        p *= 4
        a *= 9
        prod, total = divmod(a, p)
        assert 0 < total < p and prod+1 < 3**j
        if total <= prod+1:
            d = total*total-4*prod
            if d >= 0 and isqrt(d)**2 == d:
                u, v = (total-isqrt(d))//2, (total+isqrt(d))//2
                assert u >= 1 and (1+p*u)*(1+p*v) == 1+p*a
                hits.append(j)
    print("真因子窗口", limit, hits)


def mixed(first, last):
    from ctypes import CDLL, Structure, c_int, c_void_p, byref

    class Mpz(Structure):
        _fields_ = [("alloc", c_int), ("size", c_int), ("limbs", c_void_p)]

    gmp = CDLL("libgmp.so.10")
    z = Mpz()
    gmp.__gmpz_init(byref(z))
    tried = found = 0
    try:
        for a in range(first, last):
            for c in range(first, last):
                if a == c:
                    continue
                h = 2**a*3**c
                n = h**4+h*h-1
                if n % 13 not in (6, 11):
                    continue
                tried += 1
                assert not gmp.__gmpz_set_str(byref(z), hex(n).encode(), 0)
                if not gmp.__gmpz_probab_prime_p(byref(z), 6):
                    continue
                x = -pow(13, -1, n) % n
                r = h//6
                w = joint(x, 1, h**3+h, n)[0]
                assert dickson(x, h**3+h, n) == w and dickson(w, r, n) == 1
                assert dickson(x, (n+1)//6, n) == 1
                assert all(dickson(x, (n+1)//q, n) != 2 for q in (2, 3))
                print("混合通过", a, c, n.bit_length(), (h*h).bit_length(),
                      "字段末十位", w % 10**10, flush=True)
                found += 1
    finally:
        gmp.__gmpz_clear(byref(z))
    print("筛查与命中", tried, found)


if __name__ == "__main__":
    {"mixed": mixed, "exclude": exclude, "weave": weave, "directions": directions}[argv[1]](
        *map(int, argv[2:]))
