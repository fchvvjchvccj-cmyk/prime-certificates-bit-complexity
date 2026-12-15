"""精确局部容量、分裂负例、跨塔、全层和子域的独立回归。"""
from collections import Counter
from math import gcd, isqrt, prod
from sys import argv

from flint import fmpz, fmpz_mat
import race_period as rp
from race_split import local, split, recover, joint, smooth, tower
from race_jac import (Cyclo, primes, symbol, counted, Reject, index, layer,
                      cap, generate_counted)
from race_adapt import plan, certify, make
from race_minus_test import must_reject, real_gate, CASES, HIGH


def exact():
    stats = Counter()
    for n in range(5, 600):
        for q in primes(n):
            if n % q or n == q or n % 2 == 0:
                continue
            R = n
            while R % q == 0:
                R //= q
            for ell, m in [(3, 1), (3, 3), (3, 9), (3, 27), (7, 3), (7, 21), (11, 5)]:
                C, _ = layer(m, ell)
                if n % ell:
                    d, s, a, c, t, I, K, H = local(n, q, C, m)
                    assert I == gcd(m, index(q, ell), index(n, ell))
                    assert K % C == 0 and gcd(n, K) == 1
                    assert (q**a-t*n**c) % K == (n**d-s) % K == 0
                    if R == 1:
                        # 纯素数幂时关系格允许整数指数相同，取整个剩余环面。
                        assert K == q**(m//I)-(1 if pow(q, m//I, C) == 1 else -1)
                        stats['powers'] += 1
                        continue
                    pairs, E = {}, 0
                    for i in range(2*m+1):
                        for j in range(2*m+1):
                            z = q**i*R**j
                            r = z % C
                            k = min(r, C-r)
                            y = z if k == r else -z
                            E = gcd(E, y-pairs.setdefault(k, y))
                    assert E == K and len(pairs)*I == m and H <= cap(n, m, ell)
                    stats['all'] += 1
                    if ell == 3 and q*q <= n and gcd(n, 6) == 1:
                        stats['old'] += 1
                        stats['repeated'] += R*q != n
    assert stats['old'] == 388 and stats['repeated'] == 32
    print('relations', stats)
    for q, v, R in [(7, 2, 1), (7, 3, 5), (19, 2, 23), (19, 2, 1), (37, 1, 73)]:
        n = q**v*R
        C = 3 if q == 7 else 9
        *_, K, H = local(n, q, C, C//3)
        assert n % C == 1 or R != 1
        if n % C == 1:
            actual = [x for x in range(1, q**v) if pow(x, n-1, q**v) == 1]
            assert len(actual) == len(set(x % q for x in actual)) == K
        print('lift', n, q, K, H)


def evil():
    assert all(q % 4 == 3 for q in [7, 11]) and 77 % 4 == 1
    for q in (29, 31):
        rows = [{i for i in range(6) if pow(899, i, d) == q % d} for d in (5, 7)]
        assert all(rows) and not rows[0].intersection(rows[1])
        print('direction', q, rows)
    assert pow(899, 6, 35) == 1 and all(pow(899, i, 35) != 1 for i in range(1, 6))
    n = 294409
    assert prod([37, 73, 109]) == n
    for q in (37, 73, 109):
        assert q % 9 == 1 and (n-1) % (q-1) == 0
        assert local(n, q, 9, 3)[-1] == (q-1)**3
        print('split', q, split(n, q))
    assert n % 8 == 1 and not (37-1) % 8 == 0
    c = Counter()
    for p in primes(3000):
        if p % 9 == 1 and n % p:
            Cyclo(n, 3, c).canonical(p)
    assert not certify(n, '1') and not counted(n, '1')
    print('automatic', c)
    assert recover(n, 400) in (37, 73, 109, 37*73, 37*109, 73*109)
    assert recover(1009*2017, 2) == 1009
    R = Cyclo(143, 1, Counter())
    w, v = symbol(7, 3)
    assert v == [2, 3, 0] and real_gate(R, 7)
    J = R.autom(v, 1)
    assert R.power(J, 143) == R.autom(v, 143)*106 != R.autom(v, 143)
    # 精确原式的实递推也必须拒绝。
    x = J+R.autom(v, -1)
    a, b = R.ctx([]), R.one
    for _ in range(143):
        a, b = b, (x*b-7*a) % R.mod
    assert (2*b-x*a+(2*J-x)*a) % R.mod == 2*R.power(J, 143)
    R = Cyclo(1105, 3, Counter())
    assert R.checked(19, [1]) == R.one
    must_reject(R.canonical, 19)
    cat = ((3, 3), (7, 3))
    n = 1000000241
    word = format(2, '0%db' % n.bit_length())
    c = Counter()
    assert fmpz(n).is_prime() and joint(n, word, cat, cost=c)
    assert not any(joint(n, word, [t]) for t in cat)
    print('joint', [tower(n, *t, Counter()) for t in cat], c)
    for bad in (word[1:], word+'0', 'x'+word[1:], None):
        assert not joint(n, bad, cat)
    stats = Counter()
    for n in list(range(5, 350, 2))+[899, 5459, 1105, 294409, 19**2*23, 341550071728321]:
        if fmpz(n).is_prime():
            continue
        for a in range(min(n, 20)):
            w = format(a, '0%db' % n.bit_length())
            assert not joint(n, w, cat, 7)
            stats['bad'] += 1
            for full in (True, False):
                try:
                    E = smooth(n, a, 11, Counter(), full)
                except Reject:
                    continue
                if n < 1000000:
                    ok = [(q-1) % E == 0 for q in primes(n) if not n % q]
                    assert all(ok) if full else any(ok)
                    stats['passes'] += 1
    print('attacks', stats)


def adapt():
    for n in CASES+HIGH+(59049000001653371,):
        c, v = Counter(), Counter()
        for mode in ('legacy', 'rankin', 'relative'):
            assert not counted(n, '1', mode=mode) and not generate_counted(n, mode=mode)
        word = make(n, c)
        if not word:
            print('miss', n, c)
            continue
        record = plan(n, Counter())
        assert fmpz(n).is_prime() and certify(n, word, v, record) and c == v
        assert not certify(n, word, record=(record[0], record[1][:-1]))
        for bad in ('', '11', '10', None):
            assert not certify(n, bad)
        print('adaptive', n, record, v)
    for n in (294409, 5459, 19**2*23, 1009*10007, 3215031751, 341550071728321,
              1000003*1000033, 2**61-3):
        assert not fmpz(n).is_prime() and not certify(n, '1')
    n = 1+2*3**12*7**8*11**7
    assert all(n % C == 1 for C in (3**12, 7**8, 11**7))
    assert all(index(n, l) > n.bit_length()**2 for l in (3, 7, 11))
    print('three', n, [index(n, l) for l in (3, 7, 11)])


def period():
    n = 1361129467683753853853498429727073175131
    assert fmpz(n).is_prime()
    assert not rp.rectangle(5, 1, 6, 1)
    c, v = Counter(), Counter()
    w = rp.generate(n, 2*n, c, True)
    assert w and rp.verify(n, w, v, True) and c == v
    print('hybrid', n, len(w), v)
    for bad in (w[1:], w+'0', 'x'+w[1:], '1'*len(w), '0'*len(w), None):
        assert not rp.verify(n, bad, finite=True)
    assert not rp.generate(n, 0, finite=True)
    u, k, e, r, h, X, P = rp.parameters(n, True)
    ps = [p for p in primes(X) if p % r == 1][:P]
    bad = 1361129467683753853853498429727072874831
    assert fmpz(bad).is_prime() and not rp.generate(bad, 11*bad, finite=True)
    for N in (n, bad):
        K = rp.Period(N, r, h, Counter())
        assert rp.covers(131, u, K.m, K.d, r, h, ps) == (N == n)
        for p in ps[:3]:
            K.top(p, True)
        print('norm', K.m, K.d, ps[-1])
    for r, h in ((7, 1), (19, 3), (43, 7), (67, 3), (127, 3), (139, 3)):
        K = rp.Period(1000003, r, h, Counter())
        for p in [x for x in primes(30000) if x % r == 1][:4]:
            K.top(p, True)
        eps = [sum(1 if 2*(pow(g, i, r)*a % r) < r else -1 for a in K.H)
               for g in [next(x for x in range(1, r) if len({pow(x, j, r) for j in range(r)}) == (r-1)//2)]
               for i in range(K.m)]
        D = abs(int(fmpz_mat([[eps[(i-j) % K.m] for j in range(K.m)] for i in range(K.m)]).det()))
        assert 0 < D**2 <= (K.m*h*h)**K.m
        print('det', r, h, K.m, D)
    # 二次基环，直接寻找一个通过字，核对多行折回。
    for a in range(1, 100):
        try:
            rp.kummer(101, 2, 2550, 3, [2, 0, a, 1], Counter())
            print('extension', a)
            break
        except Reject:
            pass
    else:
        raise AssertionError()
    for n in (77, 899, 1105, 5459, 294409, 19**2*23):
        for a in range(2, 14):
            assert not rp.verify(n, format(a, '0%db' % (2*n.bit_length())), finite=True)


if __name__ == '__main__':
    {'exact': exact, 'evil': evil, 'adapt': adapt, 'period': period}[argv[1]]()
