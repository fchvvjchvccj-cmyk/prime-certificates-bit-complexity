"""独立检验方向、格最短向量、核验后的整段跳步和重根反例。"""
from math import gcd, isqrt
from sys import argv

from lucas_ray_check import data, power


def dickson(t, k, n):
    a, b = 2 % n, t % n
    for bit in bin(k)[2:]:
        c = (a*b-t) % n
        if bit == "0":
            a, b = (a*a-2) % n, c
        else:
            a, b = c, (b*b-2) % n
    return a


def coeff(k, s, n):
    # 二阶生成函数的二进制奇偶抽取。
    a, b = 1, s+5
    u, v = 5, 13
    while k:
        if k % 2:
            a, b = (b-a*u) % n, b*v % n
        else:
            a, b = a, (a*v-b*u) % n
        u, v = (2*v-u*u) % n, v*v % n
        k //= 2
    return a % n


def math_cases():
    index = {pow(2, i, 13): i % 3 for i in range(12)}
    assert index[11] == 1 and index[6] == 2
    assert [sum(index[x*(1-x) % 13] == i for x in range(2, 13)) for i in range(3)] == [2, 3, 6]
    total = 0
    hits = []
    for j in range(2, 81):
        if j % 6 not in (2, 4, 5):
            continue
        n, y, ok, g = data(j)
        Z = 36**j
        e = (n+1)//6
        assert e == 6**(4*j-1)+6**(2*j-1)
        start = (-4, -3) if n % 13 == 11 else (-1, 3)
        t = -pow(13, -1, n) % n
        for k in (0, 1, 2, 3, 6, Z, e):
            u, v = power(start, k, n)
            assert (u+v) % n == coeff(k, sum(start), n)
            assert (pow(13, k, n)*(dickson(t, k, n)-1)-(u+v)*(u-2*v)) % n == 0
            total += 1
        assert sum(power((1, -1), Z+1, n)) % n == 0
        if j == 2:
            assert n == 19*88469 and not ok and g != 1
            print("未绑定反例", n, g, flush=True)
        if ok:
            hits.append(j)
        assert not ok or (y*y-y+1) % n
    # 不假设外验知道起点。遍历小域，并在八十三位样例上构造整个陪集。
    for p, m in [(71, 6), (107, 6), (431, 12), (12959, 36)]:
        assert all(p % i for i in range(2, isqrt(p)+1))
        assert p % (6*m) == 6*m-1
        vals = [y for y in range(p) if sum(power((y, 1), m, p)) % p == 0]
        assert len(vals) == m
    n, y, ok, _ = data(8)
    m = 6**7
    assert ok
    values = set()
    # 未绑定反例和真实小素数处的非单位都要拒绝。
    for r in (7, 13, 19, 31):
        for t in range(r):
            if (t*t-t+1) % r == 0:
                for k in range(1, 20):
                    assert sum(power((t, 1), k, r)) % r
    for k in range(m):
        # 终端根的指数为 1 mod 6，故步进一次乘原来的六次幂。
        if not k:
            a, b = y, 1
            u, v = power((y, 1), 6, n)
        assert b
        values.add(a*pow(b, -1, n) % n)
        a, b = (a*u-b*v) % n, (a*v+b*u-b*v) % n
    assert len(values) == m
    assert all(sum(power((v, 1), m, n)) % n == 0 for v in values)
    print("对照、命中、单字段总数", total, hits, len(values), flush=True)


def norm(u):
    x, y = u
    return x*x-x*y+y*y


def cross(u, v):
    return u[0]*v[1]-u[1]*v[0]


def primitive(u):
    d = gcd(*u)
    assert d
    return u[0]//d, u[1]//d


def height2(u):
    q = norm(primitive(u))
    assert q % 9
    return q//3 if q % 3 == 0 else q


def short(u, p):
    # 行列式条件的格，含第二坐标不可逆时的整数正规形。
    x, y = u
    g = gcd(y, p)
    assert gcd(x, g) == 1
    a, b = (p//g, 0), (x*pow(y//g, -1, p//g) % (p//g), g)
    if norm(a) > norm(b):
        a, b = b, a
    while True:
        h = norm(a)
        c = norm((a[0]+b[0], a[1]+b[1]))-h-norm(b)
        q = (c+h)//(2*h)
        b = b[0]-q*a[0], b[1]-q*a[1]
        if norm(b) >= h:
            assert cross(a, u) % p == 0 and abs(cross(a, b)) == p
            return a
        a, b = b, a


def minimize(u, p):
    # p 为大于三的素数。第二个格移除一次分歧因子。
    a, b = u
    x = short(u, p)
    c, d = short((2*a-b, a+b), p)
    y = primitive((c+d, 2*d-c))
    ans = min((x, y), key=height2)
    assert height2(ans) == min(norm(x), norm((c, d)))
    assert cross(ans, u) % p == 0 and gcd(*ans) == 1
    return ans


def heights():
    total = 0
    for a in range(-32, 33):
        for b in range(-32, 33):
            if gcd(a, b) != 1:
                continue
            x, y = 1, 0
            for k in range(1, 18):
                x, y = x*a-y*b, x*b+y*a-y*b
                assert height2((x, y)) == height2((a, b))**k
                total += 1
    count = 0
    for p in range(5, 150):
        if any(p % d == 0 for d in range(2, isqrt(p)+1)):
            continue
        bound = 2*isqrt(p)+3
        best = {}
        for a in range(-bound, bound+1):
            for b in range(-bound, bound+1):
                if gcd(a, b) == 1:
                    t = a*pow(b, -1, p) % p if b % p else p
                    best[t] = min(best.get(t, p+1), height2((a, b)))
        for t in range(p+1):
            assert height2(minimize((t, 1) if t < p else (1, 0), p)) == best[t]
            count += 1
    n, _, _, _ = data(8)
    z = 36**8
    start = (-4, -3)
    for j in range(32):
        e = 6**j if j <= 16 else (z+1)*6**(j-17)
        print(j, e, height2(minimize(power(start, e, n), n)), flush=True)
    print("终端", height2(minimize(power(start, (n+1)//6, n), n)))
    print("高度与格穷举", total, count, flush=True)


def skip(t, m, e, n):
    assert m > 0 and dickson(t, m, n) == 2 % n
    q, r = divmod(e, m)
    a = dickson(t, r, n)
    return (a+q*(dickson(t, r+m, n)-a)) % n


def jumps():
    assert skip(7, 5, 6, 125) == 57
    cases = 0
    for n in range(2, 91):
        for t in range(n):
            for m in range(1, 21):
                if dickson(t, m, n) == 2 % n:
                    for e in (m+1, 6**9, 2**31, 36**41):
                        assert skip(t, m, e, n) == dickson(t, e, n)
                        cases += 1
    print("合数环回归", cases, flush=True)
    for k, h, t in [(80, 10, 5), (180, 8, 9), (240, 29, 4), (350, 95, 4), (410, 241, 4)]:
        n = 6*h*5**k-1
        b = n.bit_length()
        r = dickson(t, 6*h, n)
        assert dickson(r, 5**k, n) == 2 and gcd(dickson(r, 5**(k-1), n)-2, n) == 1
        s = 1
        while s**3 < b:
            s += 1
        m = 5**s
        x = dickson(r, 5**(k-s), n)
        assert dickson(x, m//5, n) != 2 and dickson(x, m, n) == 2
        u = v = x
        total = 0
        while total < b:
            d = min(s*s, b-total)
            v = skip(v, m, 36**d, n)
            for _ in range(d):
                u = dickson(u, 36, n)
            assert u == v
            total += d
        assert v == skip(x, m, 36**b, n)
        print("素数位长、阶、段长、交付数", b, m, s*s, (b+s*s-1)//(s*s), flush=True)


if __name__ == "__main__":
    {"math": math_cases, "height": heights, "jump": jumps}[argv[1]]()
