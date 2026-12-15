"""独立回归。小整数穷举标记字，大整数直接计算前筛并以已知因子验证拒绝。"""

from math import gcd, isqrt, prod
import sys

sys.path.insert(0, sys.argv[1])
from marked_order import compare, marked, profile


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))


def progression():
    q = 73
    while q <= 8190 or not prime(q):
        q += 936
    p = 13 + (2**24 // (q-1)+1)*(q-1)
    while not prime(p):
        p += q-1
    return p, q


def exhaustive(p, d, strict=False):
    n = p*d
    assert prime(p) and 1 < d <= p and n % 2
    b = n.bit_length()
    w = 1+3*b//8
    size = 1 << w
    assert marked(size-1, w) < p
    r = 1 << (16384*((b+16385)//16384))
    inv = pow(r, -1, n)
    stop = fermat = nonunit = late = liveunit = 0
    for i in range(size):
        x = marked(i, w)
        a = x*inv % n
        blocked = pow(a, 12, n)*x % n == x
        main = pow(a, n-1, n) == 1
        unit = gcd(x, n) == 1
        assert unit == (gcd(a, n) == 1)
        stop += blocked
        fermat += main
        nonunit += not unit
        if blocked or main:
            continue
        late += 1
        liveunit += unit
        half = pow(a, (n-1)//2, n)
        assert half not in (1, n-1)
        if not (n-1) % 6:
            z = pow(a, (n-1)//6, n)
            assert pow(z, 3, n) == half
            assert (z*z+1) % n != z and z != n-1
    g = gcd(p-1, d-1)
    assert stop <= 12 and fermat <= g and size-late <= 12+g
    if strict:
        assert prime(d) and d <= size and n % 72 == 13
        assert n % (d-1) == 13 and g == 12
        assert size-late == stop and size-liveunit <= 13+size//d
    print(f"p={p} d={d} b={b} words={size} g={g} stop={stop} fermat={fermat} "
          f"nonunit={nonunit} live_fail={late} unit_fail={liveunit}")


def close_bits():
    # 仅检查同位长、小公因子和全单位的局部性质。小规模不满足渐近起点。
    q = (1 << 21)+1
    while not prime(q):
        q += 2
    p = q + (1 << 20) + 8
    while not (prime(p) and p % 12 == q % 12 and gcd(p-1, q-1) == 12):
        p += 2
    assert p.bit_length() == q.bit_length()
    w = 1 + 3*(p*q).bit_length()//8
    assert marked((1 << w)-1, w) < q
    exhaustive(p, q)


def cross():
    # 用 r=5 实现加强的第二个同余条件，不把首段后面的候选也算作落空。
    r = 5
    p = 43
    while not (p > 8190 and prime(p) and gcd(p-1, r*7) == gcd(p+1, r*7) == 1):
        p += 72
    u = (p-1)//6
    period = 72*r
    q = 1 + period*pow(period//6, -1, u)
    while q <= 16*p+16 or not prime(q):
        q += period*u
    n = p*q
    assert n % 72 == 43 and q % (p-1) == 7 and gcd(q-1, p-1) == 6
    assert gcd((n-1)*n*(n+1), r) == 1
    odd = (n+1)//4
    span = 1 << (max(0, odd.bit_length()-4+1)//2)
    width = (span-1)//3+1
    assert all(n % (12*j+1) for j in range(1, width))
    print(f"cross primes={p},{q} first_misses={width-1}")
    exhaustive(q, p)


def actual(q):
    # 辅因子 P 不要求素，也不把此例充作已验证的半素数。
    wheel = prod(j for j in range(2, 998) if prime(j))
    seed = (wheel//13)*(q-1)
    shift = 131072 - (seed*q).bit_length()
    cofactor = 13 + (seed << shift)
    n = q*cofactor
    b = n.bit_length()
    assert b == 131072 and gcd(n, wheel) == 1 and n % 72 == 13
    assert n % (q-1) == 13
    info = profile(b)
    w = info["random_bits"]
    r = 1 << (16384*info["limbs"])
    bound = 15*b*b//23
    paid = b*(b-4-b//3)
    assert paid > bound
    print(f"large b={b} w={w} limbs={info['limbs']} q={q} limit={bound} paid_if_full={paid}")
    for i in (0, 1, (1 << w)-1):
        x = marked(i, w)
        row = compare(n, x, r)
        a = row["decoded"]
        assert a*r % n == x and not row["guard_reject"]
        unit = gcd(x, n) == gcd(a, n) == 1
        u = pow(a, (n-1)//6, q)
        v = pow(u, 3, q)
        main = v*v % q
        assert main == pow(a, 12, q) != 1
        assert u != q-1 and (u*u+1) % q != u and v not in (1, q-1)
        print(f"word_ones={i.bit_count()} unit={unit} sixth={u} half={v} total={main}")


if __name__ == "__main__":
    large, small = progression()
    exhaustive(large, small, True)
    for other in (9, 25, 105, 1001):
        exhaustive(large, other)
    close_bits()
    cross()
    actual(small)
