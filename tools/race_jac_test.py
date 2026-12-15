"""辅助素数、分量方向、核退化、证书和恶意输入回归。"""
from collections import Counter
from math import gcd, isqrt
from sys import argv
from flint import fmpz, fmpz_mat
from race_jac import (Cyclo, symbol, index, primes, verify, generate, counted,
                      small_clear, Reject, cap, enough, loss, root_up)
from race_jac_twist import twist
from race_sext import generate as word, verify as replay, parameters


def cases():
    for n in (1000003, 1000037, 1000000007, 1000000009, 2**61-1, 2**89-1,
              97, 101, 103, 131, 181, 269, 487, 1459):
        assert fmpz(n).is_prime()
        g, v = Counter(), Counter()
        cert = generate(n, g)
        assert cert and verify(n, cert, v)
        print('short', n, n%9, index(n), cert, dict(g), dict(v))
        assert not counted(n, '1')
        for z in (cert[:4], cert+'0', '000000', '111111', '00000X', None):
            assert not verify(n, z)
        gen, ver = Counter(), Counter()
        for seed in range(40):
            w = word(n, seed, twist, gen)
            if w:
                break
        assert w and replay(n, w, twist, ver)
        print('twist', n, seed, parameters(n), dict(gen), dict(ver))


def heavy():
    # 完整执行一个有正余量的分层切片，不能只凭该切片判素。
    n = 2**521-1
    m, X = 27, 131071
    c = Counter()
    R = Cyclo(n, m, c)
    for p in primes(X):
        if p%R.C == 1:
            R.canonical(p)
            if c['tops']%32 == 0:
                print('partial', p, dict(c), flush=True)
    assert c['tops'] == 236 and index(n) == 1
    start = 521
    while start > 1 and enough(521, start-1, start, m, 1, X, c['tops']):
        start -= 1
    assert start <= 260
    print('layer', start, dict(c))
    for t in (16210220612075905069, 13508517176729920889, 47829689):
        assert fmpz(t).is_prime()
        for a in range(40):
            w = word(t, a, twist)
            if w:
                break
        v = Counter()
        assert w and replay(t, w, twist, v)
        print('high', t, a, dict(v))


def evil():
    bad = (561, 1105, 1729, 2465, 2821, 6601, 41041, 825265, 2047, 1373653,
           25326001, 3215031751, 341550071728321, 3825123056546413051,
           101**2*103, 11**5*13, 1009*1013*1019, 1000003*1000033, 5**50, 7**31, 2**100)
    c = Counter()
    for n in list(bad)+[n for n in range(4, 1001) if not fmpz(n).is_prime()]:
        assert not fmpz(n).is_prime()
        assert not counted(n, '1')
        for a in range(64):
            assert not verify(n, format(a, '06b'), c)
            c['short'] += 1
        for a in range((1 << n.bit_length()) if n < 401 else 18):
            assert not word(n, a, twist, c)
            c['twisted'] += 1
        if n in bad:
            print(n, n%9, c['short'])
    print(c)
    # 常数一总能过裸顶验。实际格式没有替换标准和的位置。
    n = 1105
    R = Cyclo(n, 3, Counter())
    assert R.checked(19, [1]+[0]*8) == R.one
    try:
        R.canonical(19)
    except Reject:
        print('forged rejected')
    else:
        raise AssertionError()
    for b in range(2, 55):
        for n in range(root_up(b)**2+1, 241):
            try:
                small_clear(n, b, Counter())
                ok = True
            except Reject:
                ok = False
            assert ok == all(n%p for p in primes(root_up(b)**2))


def algebra():
    c = Counter()
    for m in (1, 3, 9, 27, 81, 243):
        C = 3*m
        a = [pow(4, j, C) for j in range(m)]
        assert len(set(a)) == m
        v = [1 if 2*r < C else -1 for r in a]
        assert sum(v) == 1
        T = fmpz_mat([[v[(i-j)%m] for i in range(m)] for j in range(m)])
        det = abs(int(T.det()))
        assert det%3 and det*det <= m**m
        q = next((p for p in primes(4000) if p > 3 and det%p == 0), None)
        if m == 9:
            S = T.snf()
            assert det == 4864 and S[8,8] == 38 and q == 19
        print('theta',m,det,q, 'lossBits',loss(m).bit_length())
        for n in range(5, 501):
            if gcd(n,6) != 1:
                continue
            I = min(m,index(n))
            assert len({s*pow(n,i,C)%C for i in range(m) for s in (1,-1)})*I == 2*m
            c['orders'] += 1
        for p in [p for p in primes(20000) if p%C == 1][:8]:
            w, J = symbol(p,C)
            R = Cyclo(1000003,m,Counter())
            assert (R.autom(J,1)*R.autom(J,-1))%R.mod == R.ctx([p])
            for u in range(1,C):
                if u%3:
                    z = pow(w,u,p)
                    r = 0
                    for y in reversed(J):
                        r = (r*z+y)%p
                    assert (not r) == (2*u<C)
                    c['valuation'] += 1
    print(c)


def local():
    c = Counter()
    for n in range(5, 600):
        if gcd(n,6) != 1 or fmpz(n).is_prime():
            continue
        for q in primes(isqrt(n)):
            if n%q:
                continue
            R, V = n, 1
            while R%q == 0:
                R //= q
                V *= q
            if R == 1:
                continue
            for m in (1,3,9,27):
                C = 3*m
                I = min(index(n),index(q),m)
                # 一坐标上的最大阶为所有带符号关系差的公因子。
                pairs = {}
                E = 0
                for a in range(2*m+1):
                    for b in range(2*m+1):
                        e = q**a*R**b
                        r = e%C
                        t = min(r,C-r)
                        w = e if t == r else -e
                        if t in pairs:
                            E = gcd(E,w-pairs[t])
                        else:
                            pairs[t] = w
                assert len(pairs)*I == m and 0<E and E**I <= cap(n,m)
                c['capacity'] += 1
                c['repeated'] += q<V
    for b in range(8, 65, 8):
        print('finite',b,[enough(b,b//2,b//2+1,m,1,4096,20) for m in (1,3,9,27)])
    print(c)


if __name__ == '__main__':
    {'heavy': heavy, 'cases': cases, 'evil': evil, 'algebra': algebra, 'local': local}[argv[1]]()
