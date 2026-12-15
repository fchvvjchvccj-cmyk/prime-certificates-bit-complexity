"""在云端按独立分片运行。构造样本后仅把整数交给制证器。"""
import sys
from itertools import product
from math import factorial, prod, log
from flint import fmpz
import race_interval as old
import race_interval_cut as cut
from race_sieve import *
from race_sieve_end import roots, near, hit, signed, ceiling_cube


def samples():
    for k in (6, 12, 24, 50, 100, 170):
        A = 1 << k
        for r in range(2, 1000000, 2):
            C = 100*A*A+A*A//3+r
            n = A*C+1
            if C % 3 == 0 or gcd(C, 5*7*11) != 1 or (n+1) % 9 or not fmpz(n).is_prime():
                continue
            if old.front(n) or old.smooth(n) or cut.plan(n):
                continue
            if (route := plan(n, Counter())) and 1 < route[-1] < route[2]//9:
                break
        else:
            raise AssertionError(k)
        G, V = Counter(), Counter()
        for t in range(128):
            c = generate(n, t, cost=G)
            if c and trace(int(c[n.bit_length():], 2), route[2]//3, n, Counter()) != 2:
                break
        assert c and verify(n, c, V) and trace(int(c[n.bit_length():], 2), route[2]//3, n, Counter()) != 2
        b = n.bit_length()
        assert not any(verify(n, s) for s in ('', c[:-1], c+'0', 'x'+c[1:], '1'*(2*b)))
        w, h = int(c[:b], 2), int(c[b:], 2)
        _, _, P, H, lo, hi, J = route
        assert not old.make(n) and not cut.generate(n)
        # 强制改成阶整除 P/3 的字段，检查一次真实缺失。
        u = trace(h, 3, n, Counter())
        assert trace(u, P//3, n, Counter()) == 2
        assert check(n, route, w, u, Counter())
        print('case', k, r, b, t, H, hi-lo+1, J, P//J, 'G', dict(G), 'V', dict(V))


def sweep():
    stats = Counter()
    for n in range(5, 200001, 4):
        if not plan(n, Counter()):
            continue
        pr = fmpz(n).is_prime()
        stats["prime" if pr else "composite"] += 1
        got = next((c for t in (2, 4, 6, 8) if (c := generate(n, t))), None)
        if got:
            assert pr and verify(n, got)
            stats["accepted"] += 1
            if not old.front(n) and not old.smooth(n) and not cut.plan(n):
                stats["new"] += 1
        if not pr and n < 500:
            b = n.bit_length()
            for w in range(n):
                for h in range(n):
                    assert not verify(n, format(w, f'0{b}b')+format(h, f'0{b}b'))
                    stats["evil"] += 1
    print('sweep', stats)


def covers():
    count = 0
    for A, f, x, y, s in product(range(4, 14), range(1, 16), range(1, 7), range(1, 7), (-1, 1)):
        i, j = f*x, f*y
        C = A*i*j+j+s*i
        for H in (f, f+1):
            a, b, c, d = segmented(A, C, H, s)
            assert C % lcm(a, b) == b % c == c % d == 0
            assert (a if f < H else d) % f == 0
        if x != y and s == -1:
            m = A*f
            t = (C//f) % m
            rho = min(t, m-t) if t else m
            assert (m-1)*rho+m <= C//f
        count += 1
    print('true pairs', count)
    seen = set()
    for A in range(4, 51):
        for C in range(5, 3000):
            n = A*C+1
            if n % 2 == 0 or not fmpz(n).is_prime():
                continue
            rows = []
            for H in range(2, 9):
                a, b, c, d = segmented(A, C, H)
                j = lcm(a, b)
                if j == C and max(a, b) < C and "two" not in seen:
                    print("two", n, A, C, H, a, b)
                    seen.add("two")
                if d < c and "square" not in seen:
                    print("square", n, A, C, H, a, b, c, d)
                    seen.add("square")
                for h, z in rows:
                    if gcd(z, j) < min(z, j) and "meet" not in seen:
                        print("meet", n, A, C, h, z, H, j, gcd(z, j))
                        seen.add("meet")
                rows.append((H, j))
            if len(seen) == 3:
                return
    assert False, seen


def terminal():
    c = Counter()
    for q, e, b, m in product(range(1, 4), range(-6, 7), range(-9, 10), range(-10, 11)):
        assert roots(q, e, b, m, 12, c) == {z for z in range(-12, 13) if ((q*z+e)*z+b)*z+m == 0}
    for A in (262144, 262145, 2**24, 2**30):
        for i, k in product(range(1, 10), range(-5, 6)):
            j = i+A//7+A*k
            if j == 0:
                continue
            x, y = (i, j) if j > 0 else (-j, -i)
            if y < 1:
                x, y = i-A//7-A*k, i
            n = (1+A*x)*(A*y-1)
            if ((n+1)//(A*A))**3 <= A**4:
                f = hit(n, A, c)
                assert f and n % f == 0
                c["pairs"] += 1
    A = 2**18
    for t in range(1, 1000):
        n = A*(A*A+2*t+1)-1
        if fmpz(n).is_prime():
            for v in range(3, 300):
                h = trace(v, (n+1)//A, n, Counter())
                if signed(n, A, h, [2], c):
                    assert not signed(n, A, 2, [2])
                    print('signed', n, A, h, c)
                    return
    raise AssertionError()


def mass():
    for k, a, b, s in [(6,51,55,1),(7,43,55,1),(6,42,55,2),(6,42,62,2),(7,36,54,2)]:
        v = s*log(b/a)
        w = v**k/factorial(k)
        print(k, a, b, w*(1-k*v/(k+1)), w)
    for p in range(5, 1000, 2):
        if not fmpz(p).is_prime():
            continue
        assert 4*sum(jacobi(i,p) != -1 and jacobi(i+1,p) != -1 for i in range(p)) == p+2+jacobi(-1,p)
        for x in range(min(16, p)):
            a, b = 2, x
            for i in range(36):
                assert trace(x, i, p, Counter()) == a
                a, b = b, (x*b-a) % p
    for M in range(9, 301, 2):
        for k in range(2, isqrt(M)+1):
            v = M*M
            A = 1 << (2*M**3-1).bit_length()
            for t in ((k*v+1)//2, ((k+1)*v-1)//2):
                C = M*(v+A*t)
                assert 2*(C-C%A)//(A*(C%A)) == k and C % 2 and A*C <= k*A**3
    print('mass OK')


if __name__ == '__main__':
    {'samples':samples, 'sweep':sweep, 'covers':covers, 'terminal':terminal, 'mass':mass}[sys.argv[1]]()
