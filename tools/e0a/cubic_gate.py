"""三次循环环见证、同步终检与独立小样本核对。只在云端运行。"""
from math import gcd, isqrt, prod
from itertools import count

ONE, X = (1, 0, 0), (0, 1, 0)


def mul(u, v):
    a, b, c = u
    x, y, z = v
    e = b*z+c*y+c*z*t
    return ((a*x+e) % n, (a*y+b*x+c*z+(t+3)*e) % n,
            (a*z+b*y+c*x+(t+3)*c*z+t*e) % n)


def power(x, k):
    assert k >= 0
    y = ONE
    while k:
        if k & 1:
            y = mul(y, x)
        x = mul(x, x)
        k //= 2
    return y


def sig(x):
    a, b, c = x
    s = (t+2, t, -1)
    return tuple((i+b*j+c*k) % n for i, j, k in zip((a, 0, 0), s, mul(s, s)))


def norm(x):
    a, b, c = mul(x, mul(sig(x), sig(sig(x))))
    assert b == c == 0
    return a


def act(x, a, b):
    y = sig(x)
    z = sig(y)
    k = min(0, a, b)
    return mul(mul(power(x, a-k), power(y, b-k)), power(z, -k))


def seed(c):
    u = (c, 1, 0)
    y = sig(u)
    inv = pow(norm(u), -1, n)
    return mul(mul(mul(u, sig(y)), sig(sig(y))), (inv, 0, 0))


def divide(a, b, c, d):
    # 除以 c-dω，ω²+ω+1=0
    m = c*c+c*d+d*d
    x, y = a*(c+d)-b*d, a*d+b*c
    assert x % m == y % m == 0
    return x//m, y//m


def prime_small(x):
    return x >= 2 and all(x % i for i in range(2, isqrt(x)+1))


def eisen(q, r):
    for a in range(1, isqrt(q)+1):
        for b in range(1, isqrt(q)+1):
            if a*a+a*b+b*b == q and (a-b*r) % q == 0:
                return a, b
    raise ValueError(q)


def clear(a, b, s):
    disc = s*s-4*a*b*n
    if disc < 0 or isqrt(disc)**2 != disc:
        return True
    for z in (isqrt(disc), -isqrt(disc)):
        x, u = divmod(s+z, 2*a)
        y, v = divmod(s-z, 2*b)
        if not u and not v and x > 1 and y > 1 and x*y == n:
            return False
    return True


def gate(a, b, m):
    r, s = n % m, n*n % m
    return bool((a+b)*n < m**3 and n % r and n % s and
            clear(a, b, (a+b*n) % (m*m)) and
            clear(1, 1, pow(n*n, -1, m*m)*(n+n**4) % (m*m)))


def validate(a, b, factors, points):
    m = a*a+a*b+b*b
    assert m == prod(factors) and n > 1 and a > 0 and b > 0
    assert gcd(m, 3*b) == 1 and (b*n-a) % m == 0
    assert gcd(n, t*t+3*t+9) == 1
    assert all(norm(u) == 1 and power(u, a) == power(sig(u), b) for u in points)
    d = 1
    masks = []
    for q in sorted(set(factors)):
        assert prime_small(q)
        i, j = divide(a, -b, *eisen(q, n))
        vals = []
        for u in points:
            x, y, z = act(u, i, j)
            vals.append(norm((x-1, y, z)))
        masks.append([bool(v) for v in vals])
        d = d*next((v for v in vals if v), 0) % n
    return d, masks


def example():
    global n, t
    a, b = 1, 0
    factors = [q for q in range(7, 151, 6) if prime_small(q)]
    for q in factors:
        c, d = next((c, d) for c in range(1, q) for d in range(1, q)
                    if c*c+c*d+d*d == q)
        a, b = a*c-b*d, a*d+b*c+b*d
        while a < 0 or b < 0:
            a, b = -b, a+b
    m = prod(factors)
    assert a*a+a*b+b*b == m
    r = a*pow(b, -1, m) % m
    for k in count(m*isqrt(m)//2):
        n = k*m+r
        if pow(2, n-1, n) != 1 or not gate(a, b, m):
            continue
        for t in range(32):
            if gcd(n, t*t+3*t+9) != 1 or power(X, n) != sig(X):
                continue
            beta = divide(n, -1, a, b)
            bank = []
            for c in range(20):
                u = act(seed(c), *beta)
                d, rows = validate(a, b, factors, [u])
                if d:
                    continue
                for j, v in bank:
                    z, masks = validate(a, b, factors, [v, u])
                    if gcd(z, n) == 1:
                        # 在每个主分量选系数零或一，合成一份见证。
                        k0 = 0
                        for q, row in zip(factors, masks):
                            if not row[0]:
                                k0 += (m//q)*pow(m//q, -1, q)
                        single = mul(v, power(u, k0 % m))
                        result, _ = validate(a, b, factors, [single])
                        assert gcd(result, n) == 1
                        print("fusion k", k0 % m, "single verified")
                        print("n,bits,M,A,B,t,seeds", n, n.bit_length(), m, a, b, t, j, c)
                        print("factors", factors, "missing", [[q for q, row in
                              zip(factors, masks) if not row[i]] for i in (0, 1)])
                        print("beta,points,D", beta, v, u, z)
                        print("old double points upper", 2*m.bit_length(), "goal", 3*n.bit_length())
                        return
                bank.append((c, u))
    raise AssertionError

def checks():
    global n, t
    # 小素数上逐个核对定向参数、射影直线差集和降阶。
    hits = 0
    for n in range(5, 84):
        if not prime_small(n):
            continue
        good = [z for z in range(n) if oriented(z)]
        assert 3*len(good) == n+1-sum((j*j+j+1) % n == 0 for j in range(n))
        t = good[0]
        line = [ONE]+[seed(i) for i in range(n)]
        assert len({mul(x, mul(sig(y), sig(sig(y)))) for x in line for y in line
                    if x != y}) == n*n+n
        for q in range(7, n*n+n+2, 6):
            if (n*n+n+1) % q or not prime_small(q):
                continue
            a, b = eisen(q, n)
            beta = divide(n, -1, a, b)
            for x in line:
                u = act(x, *beta)
                d, _ = validate(a, b, [q], [u])
                assert bool(d) == (u != ONE) and power(u, q) == ONE
            if (n*n+n+1) % (q*q) == 0:
                a, b = eisen(q*q, n)
                beta = divide(n, -1, a, b)
                for x in line:
                    u = act(x, *beta)
                    d, _ = validate(a, b, [q, q], [u])
                    assert bool(d) == (power(u, q) != ONE) and power(u, q*q) == ONE
                hits += 1
    assert hits > 0
    print("orientation and Singer checks passed; repeated cases", hits)
    # 找各模数分别成立、合并后却没有共同指数的半素数。
    for p in range(5, 600):
        if not prime_small(p):
            continue
        for q in range(p, 600):
            if not prime_small(q):
                continue
            n = p*q
            if (n*n+n+1) % 91:
                continue
            if all(p % m in (1, n % m, n*n % m) for m in (7, 13)) and (
                    p % 91 not in (1, n % 91, n*n % 91)):
                a, b = next((a, b) for a in range(1, 10) for b in range(1, 10)
                            if a*a+a*b+b*b == 91 and (b*n-a) % 91 == 0)
                if gate(a, b, 91):
                    print("false if unsynchronized", n, p, q, a, b)
                    return
    raise AssertionError


def oriented(z):
    global t
    t = z
    return gcd(n, t*t+3*t+9) == 1 and power(X, n) == sig(X)


if __name__ == "__main__":
    checks()
    example()
