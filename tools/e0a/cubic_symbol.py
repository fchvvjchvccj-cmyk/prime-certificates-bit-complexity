"""云端核对三次互反算法、独立有限域算法与连续参数窗口。数字 0 表示单位符号，None 表示非单位。"""
from math import gcd, prod, isqrt
from fractions import Fraction
from itertools import product
from collections import Counter
from random import Random
import cubic_gate as cg
from cubic_recover import factors
from cubic_local import norm, quotient, times


def symbol(pair, d):
    # 分母始终是主元。每次消去分子中全部 1-ω，旋转至主元再交换。
    assert d > 0 and d % 3
    a, b = pair
    c, e = d, 0
    j = 0
    while norm((c, e)) > 1:
        assert c % 3 and e % 3 == 0
        u, v = times(quotient((a, b), (c, e)), (c, e))
        a, b = a-u, b-v
        if a == b == 0:
            return None
        assert norm((a, b)) < norm((c, e))
        while (a+b) % 3 == 0:
            a, b = (2*a-b)//3, (a+b)//3
            j -= (c*c-1)//3
        while b % 3:
            a, b = -b, a-b
            j -= (c*c-c*e-1)//3
        a, b, c, e = c, e, a, b
    return j % 3


def power(x, k, p):
    r = (1, 0)
    while k:
        if k & 1:
            r = tuple(a % p for a in times(r, x))
        x = tuple(a % p for a in times(x, x))
        k //= 2
    return r


def local(x, p):
    if not norm(x) % p:
        return None
    a, b = x
    if p % 3 == 1:
        c = pow(norm(x), -1, p)
        # 分裂时计算两个共轭分量的比值。
        x = tuple(t*c % p for t in times(x, x))
        k = (p-1)//3
    else:
        k = (p*p-1)//3
    return [(1, 0), (0, 1), (p-1, p-1)].index(power(x, k, p))


def beta(n, z):
    return (1+n*z, n)


def direction():
    counts = Counter()
    for q in range(5, 160):
        if not cg.prime_small(q):
            continue
        eps = 1 if q % 3 == 1 else -1
        h = (q-eps)//3
        cg.n = q
        seen = Counter()
        for t in range(q):
            cg.t = t
            j = symbol((t, -3), q)
            assert j == local((t, -3), q)
            seen[j] += 1
            if j is not None:
                assert symbol((-t-3, -3), q) == -j % 3
                u = cg.X
                for _ in range(j):
                    u = cg.sig(u)
                assert all((a-b) % q == 0 for a, b in zip(u, cg.power(cg.X, q)))
            else:
                assert (t*t+3*t+9) % q == 0
            counts[eps] += 1
        assert [seen[j] for j in (0, 1, 2, None)] == [h-1, h, h, 1+eps]
    print('Shanks inert/split', counts)


def binary(n, q, z):
    u = 1+n*z
    m = symbol((u, n), q)
    if m is None:
        return
    roots = int(n % q == 0)
    for x in range(q):
        roots += (n*(x**3-3*x-1)+3*u*x*(x+1)) % q == 0
    assert roots == (3 if m == 0 else 0)


def mass():
    n = 1009
    largest = (0, 0)
    checked = 0
    for d in range(5, 600):
        if gcd(d, 6) != 1:
            continue
        fs = factors(d)
        A = [q for q, e in fs.items() if e % 3]
        if not A:
            continue
        R = {q: Fraction(q-(2 if q % 3 == 1 else 0), q) for q in fs}
        expected = (prod(R.values())+2*(-1)**len(A)*prod(v for q, v in R.items()
                                                          if q not in A)/Fraction(prod(A)))/3
        wins = 0
        for z in range(d):
            pair = beta(n, z)
            j = symbol(pair, d)
            js = [(local(pair, p), e) for p, e in fs.items()]
            assert j == (None if any(x is None for x, _ in js) else sum(x*e for x, e in js) % 3)
            wins += j == 0
            checked += 1
        assert Fraction(wins, d) == expected <= Fraction(19, 55)
        largest = max(largest, (expected, d))
    print('CRT words, sharp example', checked, largest)
    assert largest[0] == Fraction(19, 55)


def ds(n):
    cubes = set(x**3 for x in range(1, isqrt(isqrt(n))+2) if x**3 <= isqrt(n))
    return [x for x in range(2, isqrt(n)+1) if gcd(x, 6) == 1 and x not in cubes]


def surviving(n, L):
    return [d for d in ds(n) if all(symbol(beta(n, z), d) == 0 for z in L)]


def shifts():
    total = 0
    n = 1009
    for d in ds(n*n):
        A = [p for p, e in factors(d).items() if e % 3]
        if d == n:
            continue
        assert any(symbol(beta(n, z), d) != 0 for z in range(sum(A)))
        total += 1
    assert surviving(29, [4]) == [5] and not surviving(29, [0])
    assert symbol(beta(29, 4), 29) == symbol(beta(29, 0), 29) == 0
    for m in (25, 35, 49, 55, 121, 125, 1001):
        assert surviving(m, range(20))
    for q in (5, 7, 11, 13, 19, 37, 67):
        for z in range(q):
            for m in (q, 2*q, 29, 1009):
                binary(m, q, z)
    print('period tests', total, 'identical reduced forms, distinct survivor sets', 29, [5], [])
    for h in (2, 3, 4):
        largest = {1: 0, 2: 0}
        for q in range(5, 500):
            if not cg.prime_small(q):
                continue
            base = [symbol(beta(n, z), q) for z in range(q)]
            hist = Counter(tuple((base*2)[z:z+h]) for z in range(q))
            peak = max(v for key, v in hist.items() if None not in key)
            diff = max(0, peak*3**h-q)
            assert diff**2 <= (3**h-1)**2*(2*h-1)**2*q
            largest[q % 3] = max(largest[q % 3], peak/q)
        print('block length, peak up to 500', h, largest)


def experiment():
    direction()
    mass()
    shifts()
    rng = Random(1213)
    for _ in range(500):
        d = 6*rng.randrange(1, 2000)+1
        a, b = rng.randrange(-10**8, 10**8), rng.randrange(-10**8, 10**8)
        j = symbol((a, b), d)
        fs = [(local((a, b), q), e) for q, e in factors(d).items()]
        assert j == (None if any(x is None for x, _ in fs) else sum(x*e for x, e in fs) % 3)
    print('random reciprocity checks passed')


if __name__ == '__main__':
    experiment()
