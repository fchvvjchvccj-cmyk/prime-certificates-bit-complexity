"""第 33 轮。小素数真值仅用于回归，两个外验入口均不查真值。"""
from collections import Counter
from math import gcd, isqrt
from sys import argv
from flint import fmpz
from race_sext import Algebra, Reject, generate, tower, verify, parameters
from race_sext_fixed import (orbit, carriers, smooth, rows, fixed, recover,
                             product, tree, evaluate, batch, refine, public_covers)
from race_sieve import plan
from race_sieve_parity import route


def samples(large=False):
    cases = (2**61-1, 2**89-1) if large else (7, 11, 1000003, 1000037, 1000000009, 1000000007)
    for n in cases:
        assert fmpz(n).is_prime()
        print(n, 'previous', bool(plan(n, Counter())), bool(route(n)), parameters(n))
        for gate in ((tower, fixed) if n.bit_length() <= 32 else (tower,)):
            total = Counter()
            for seed in range(100):
                cert = generate(n, seed, gate, total)
                if cert:
                    break
            assert cert
            fresh = Counter()
            assert verify(n, cert, gate, fresh)
            print(gate.__name__, seed, dict(total), dict(fresh))
            for bad in ('', cert+'1', 'X'+cert[1:], cert[1:], '1'*len(cert), None):
                assert not verify(n, bad, gate)


def sweep():
    c = Counter()
    t = Counter()
    assert not generate(57181, 19, tower, t) and t['checked'] == 1
    print('late', t)
    assert pow(2, 16, 15) == 1 and pow(2, 16%14, 15) == 4
    assert pow(2, 22, 21) != pow(2, 22%22, 21)
    for n in range(5, 801):
        if gcd(n, 6) != 1:
            continue
        if fmpz(n).is_prime():
            for gate in (tower, fixed):
                if n <= 107:
                    k = sum(bool(generate(n, a, gate)) for a in range(n))
                    if gate is tower:
                        assert k == (n-(1 if n%6 == 1 else -1))*2//3
                    c[gate.__name__+'_all'] += k
                else:
                    k = any(generate(n, a, gate) for a in range(20))
                c[gate.__name__+'_pass'] += bool(k)
            c['prime'] += 1
            continue
        c['composite'] += 1
        for a in range(1 << n.bit_length()):
            for gate in (tower, fixed):
                t = Counter()
                assert not generate(n, a, gate, t), (n, a, gate)
                c[gate.__name__] += 1
                c[gate.__name__+'_after_seed'] += t['ring_mul'] > 0
                c[gate.__name__+'_checks'] += t['checked']
    print(c)


def cover():
    c = Counter()
    for s in (1, -1):
        for a in (6, 12, 18, 24, 54, 96, 162):
            for i in range(1, 110):
                for j in (1, 2, 3, 5, 6, 11, 31, 100, 187, 1000, 24001):
                    for sign in ((1, -1) if s < 0 else (1,)):
                        x, y = 1+sign*a*i, 1+s*sign*a*j
                        N = x*y
                        A, C = smooth(N)
                        if A != a:
                            continue
                        if abs(x) > abs(y):
                            x, y = y, x
                        u, v = (x-1)//A, (y-1)//A
                        t = u*C % 6
                        cost = Counter()
                        data = list(rows(N, A, cost))
                        assert all(hi-lo+1 <= 5*cost['K']+3 for _, _, _, _, lo, hi in data)
                        for row in data:
                            narrow = refine(A, C, row, t)
                            if narrow is None:
                                continue
                            p, q, off, step, lo, hi, _ = narrow
                            m, r = divmod(p*x+q*y-off, step)
                            if not r and lo <= m <= hi:
                                try:
                                    recover(abs(N), p, q, off+step*m, cost)
                                except Reject:
                                    break
                                raise AssertionError('未恢复因子')
                        else:
                            raise AssertionError((A, x, y, data))
                        c[s, t] += 1
                        D = u*v
                        ell = t if t%2 == 0 else (1-t)%6
                        assert (D-ell*(1-ell))%6 == 0
                        for z, P in carriers(N).items():
                            E = gcd(P, x-pow(N, t, P))
                            assert (y-pow(N, (1-t)%6, P))%E == 0
                            if ell == 2 and z == 3:
                                assert (N*D+(N+1)*C*C)%(E*E) == 0
                                assert ((C-A*D)**2-4*D)%(9*E*E) == 0
                                c['lift'] += E > 1
                            elif z == 3 or ell == 0:
                                assert D%E == 0
                            else:
                                assert ((ell//2)*(N+1)-A*A*D)%E == 0
    print(c)


def integer_covers():
    c = Counter()
    for s in (1, -1):
        for A in (6, 12, 18, 54):
            for u in range(1, 37):
                for v in (1, 2, 5, 12, 31, 205, 1501):
                    x, y = 1+A*u, 1+s*A*v
                    N = x*y
                    a, C = smooth(N)
                    if a != A:
                        continue
                    results = public_covers(N, Counter())
                    j = u*C%6
                    ell = j if j%2 == 0 else (1-j)%6
                    for m, P in carriers(N).items():
                        E = gcd(P, x-pow(N, j, P))
                        J = results[ell, m]
                        assert P%J == 0 and J%E == 0
                        c[ell, m] += 1
                        c['nontrivial'] += E > 1
                        c['full'] += J == P
    for N in (1000003, -1000037, 1000000009, -1000000007):
        print(N, public_covers(N, Counter()))
    print(c)


def algebra():
    c = Counter()
    for n in range(5, 240):
        if gcd(n, 6) != 1:
            continue
        for a in range(min(20, n)):
            try:
                R = Algebra(n, a, Counter())
                values = orbit(R)
            except Reject:
                continue
            for m, P in carriers(R.N).items():
                v = values[m]
                assert R.power(v, P) == R.one
                pts = [R.power(v, i*i) for i in range(9)]
                f = tree(R, pts[:6])[0]
                vals = evaluate(R, f, tree(R, pts))
                assert vals == [product(R, [R.sub(z, y) for y in pts[:6]]) for z in pts]
                c['multipoint'] += 1
                if not fmpz(n).is_prime() or len({str(x) for x in pts}) < 4:
                    continue
                data = [(1, 0, 1, 1, 0, 2, j) for j in range(6)]
                res = batch(R, v, P, data)
                want = product(R, [R.sub(R.power(v, (pow(R.N, j, P)-1)%P), R.power(v, i))
                                   for j in range(6) for i in range(3)
                                   if R.power(v, (pow(R.N, j, P)-1)%P) != R.power(v, i)])
                assert res == want
                c['derivative'] += 1
    print(c)


if __name__ == '__main__':
    {'integer': integer_covers, 'samples': samples, 'large': lambda: samples(True), 'sweep': sweep, 'cover': cover, 'algebra': algebra}[argv[1]]()
