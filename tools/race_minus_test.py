"""第三十五轮的独立有限核查。测试用素性机只作结果对照。"""
from collections import Counter
from fractions import Fraction
from math import gcd
from flint import fmpz_mat, fmpz
from race_jac import (Cyclo, Reject, enough, primes, layer, index, loss, choose,
                      symbol, replay_plan, generate, verify, counted, generate_counted)


def must_reject(f, *args):
    try:
        f(*args)
    except Reject:
        return
    raise AssertionError(args)


def determinant(ell, m):
    C, _ = layer(m, ell)
    g = next(a for a in range(1, C) if gcd(a, C) == 1 and pow(a, m, C) == 1
             and len({pow(a, i, C) for i in range(m)}) == m)
    v = [1 if 2*pow(g, i, C) < C else -1 for i in range(m)]
    D = abs(int(fmpz_mat([[v[(i-j)%m] for j in range(m)] for i in range(m)]).det()))
    a, j = 2, 1
    while a not in (1, C-1):
        a, j = 2*a%C, j+1
    E = ((1 << j)-(1 if a == 1 else -1))**(m//j)
    h, rem = divmod(D*2*C, E << m)
    # 另以一阶伯努利和的整矩阵核对，未使用倍乘因子。
    r = [2*pow(g, i, C)-C for i in range(m)]
    bern = abs(int(fmpz_mat([[r[(i-j)%m] for j in range(m)] for i in range(m)]).det()))
    assert bern == h*(2*C)**(m-1)
    assert not rem and 0 < h*D <= loss(m, ell)
    if ell == 7:
        assert D%7 and E == 2**m-1
    if ell == 3:
        assert D%3 and E == 2**m+1
    if C == 27:
        assert D == 4864 and D%19 == 0
    print('det', C, D, E, h, [loss(m, ell, a).bit_length() for a in
          (MODES if ell == 3 else ['relative'])])
    for n in range(5, 380):
        if n%ell:
            d = next(i for i in range(1, m+1) if pow(n, i, C) in (1, C-1))
            assert gcd(m, index(n, ell)) == m//d


def real_gate(R, p):
    # 用实子域的首一最小多项式计算相邻两项。此处基转换采用便于对照的直接递推。
    C, n, x = R.C, R.n, R.ctx.gen()
    _, v = symbol(p, C, R.ell)
    J, B = R.autom(v, 1), R.autom(v, -1)
    assert (J*B)%R.mod == R.ctx([p%n])
    U = J*J*pow(p, -1, n)%R.mod
    tr = (U+B*B*pow(p, -1, n))%R.mod
    D = [R.one*2, x]
    for _ in range(2, C):
        D.append(x*D[-1]-D[-2])
    psi = R.one+sum(D[i] for i in range(C//R.ell, R.m+1, C//R.ell))
    assert psi.degree() == R.m
    T = sum((D[i]*int(a) for i, a in enumerate(tr.coeffs())), R.ctx([]))*pow(2, -1, n)%psi
    assert T.degree() < R.m
    a, b = R.ctx([]), R.one
    for bit in bin(n//2)[2:]:
        c, d = a*(2*b-T*a)%psi, (b*b-a*a)%psi
        a, b = (c, d) if bit == '0' else (d, (T*d-c)%psi)
    def lift(f):
        out, t = R.ctx([]), x+x**(C-1)
        for coef in reversed(f.coeffs()):
            out = (out*t+int(coef))%R.mod
        return out
    assert lift(T) == tr
    H = (lift(b)*J-lift(a)*B)%R.mod
    assert H == J*R.power(U, n//2)%R.mod
    Y = R.autom(v, n)
    hit = H in (Y, -Y)
    if hit:
        assert R.power(U, n) == Y*Y*pow(p, -1, n)%R.mod
    if fmpz(n).is_prime():
        assert hit and H == Y*pow(p, n//2, n)
    return hit


MODES = ('legacy', 'rankin', 'relative')
CASES = (1000003, 1000037, 1000000007, 1000000009, 2**61-1, 2**89-1)
HIGH = (28807812721063, 113941476238633, 6080959622078176701727)


def main():
    assert Fraction(49000, 242501)-Fraction(101, 500) > Fraction(61, 10**6)
    assert 3*100*10**10*12**2 > 404*10**12
    for ell, dims in [(3, [1, 3, 9, 27, 81]), (7, [3, 21, 147]), (11, [5, 55]), (31, [15])]:
        for m in dims:
            determinant(ell, m)
    for mode in MODES:
        hits = [u for u in range(1, 521) if enough(521, u, u+1, 27, 1, 131071, 236, 3, mode)]
        assert hits == list(range(hits[0], 521))
        print('cut', mode, hits[0], loss(27, 3, mode))
    for n in CASES+HIGH+(2**521-1,):
        assert fmpz(n).is_prime()
        for mode in MODES:
            assert not counted(n, '1', mode=mode) and generate_counted(n, mode=mode) is None
        try:
            ell, _ = choose(n)
            strategy = ell
        except Reject:
            strategy, ell = None, 3
        print('case', n.bit_length(), n if n.bit_length()<100 else 'M521',
              index(n, 3), index(n, 7), strategy, end=' ')
        if n in HIGH:
            assert choose(n) == ((7, 3, 11)[HIGH.index(n)], 1)
        if n.bit_length() == 521:
            print('仅验分层，独立重幂见 heavy')
            continue
        for joint in (False, True):
            c = Counter()
            word = generate(n, c, ell=ell, joint=joint)
            if word:
                c = Counter()
                assert verify(n, word, c, ell, joint)
                for bad in (word[:-1], word+'0', None, '0x1100'):
                    assert not verify(n, bad, ell=ell, joint=joint)
            elif n in HIGH:
                raise AssertionError(n)
            print((word, c['tops'], c['link'], c['gcd']), end=' ')
        print()
    n = 59049000001653371
    assert fmpz(n).is_prime() and choose(n) == (7, 1)
    assert generate(n) is None and generate(n, ell=7) == '001100'
    assert verify(n, '001100', ell=7) and not verify(n, '001100')
    print('接管', n, index(n), index(n, 7))
    c = Counter()
    for n in (19**2, 19**2*23, 19**3*31, 53*103, 561, 1105, 1729, 2465, 2821, 6601, 41041, 825265):
        for ell in (3, 7, 11):
            for joint in (False, True):
                for w in (12, 28):
                    assert not verify(n, format(w, '06b'), c, ell, joint)
            assert not counted(n, '1')
    print('evil', dict(c))
    for ell, m in ((3, 9), (7, 3), (7, 21), (11, 5)):
        C, _ = layer(m, ell)
        p = next(p for p in primes(3000) if p%C == 1)
        hits = []
        for n in (19, 19**2, 19**2*23, 5459, 1105, *HIGH, *CASES):
            if gcd(n, ell*p) == 1:
                hits.append(real_gate(Cyclo(n, m, Counter(), ell), p))
        print('real', C, p, sum(hits), len(hits))
    # 19 在行列式坏素数中，模平方的主单位层上展示非平凡核。
    R = Cyclo(19**2, 9, Counter())
    x = R.ctx.gen()
    def theta(f):
        y = R.one
        for i in range(9):
            a = pow(4, i, 27)
            y = y*R.autom(f.coeffs(), pow(a, -1, 27)*(1 if 2*a < 27 else -1))%R.mod
        return y
    seed = x-x**26
    for j in range(1, 19):
        y = sum((R.autom(seed.coeffs(), pow(4, i, 27))*pow(j, i, 19) for i in range(9)), R.ctx([]))
        f = (R.one+19*y)%R.mod
        if f != R.one and theta(f) == R.one:
            assert f*R.autom(f.coeffs(), -1)%R.mod == R.one
            print('kernel', j, f)
            break
    else:
        raise AssertionError('没有找到坏素数的核')
    R = Cyclo(1105, 3, Counter())
    assert R.checked(19, [1]) == R.one
    must_reject(R.canonical, 19)
    plan = [(1, 13, 1), (3, 37, 1)]
    replay_plan(1000003, 3, plan, Counter(), tuple(plan))
    must_reject(replay_plan, 1000003, 3, plan, Counter(), tuple(plan[:-1]))
    must_reject(replay_plan, 1000003, 3, [(3, 17, 1)], Counter())
    n = 1+2*3**10*7**8
    assert gcd(index(n), 81) == 81 and gcd(index(n, 7), 147) == 147
    def dickson(k, modulus):
        a, b = 2, 8190
        for _ in range(k):
            a, b = b, (8190*b-a)%modulus
        return a
    assert 53*103 == 5459 and dickson(1365, 5459) == dickson(341, 1365) == 0
    assert 8190%5459 == 2731
    print('完毕，伪造、缺层、完全分裂、三门反例均已核对')


if __name__ == '__main__':
    main()
