"""仅在云端运行。未知余因子的阶分层、支撑饱和及多条件最优下界。"""
from math import gcd, lcm, prod
from fractions import Fraction
from itertools import combinations, product
from collections import Counter
from random import Random
from cubic_parts import blocks, phi, positive
import cubic_gate as cg
from cubic_local import alpha


def factors(m):
    # 只供已公开的参数、最优界对照或外部真值检查。
    f = {}
    p = 2
    while p*p <= m:
        while not m % p:
            f[p] = f.get(p, 0)+1
            m //= p
        p += 1
    if m > 1:
        f[m] = 1
    return f


def frontier(m, gs):
    f = factors(m)
    states = {1}
    for g in gs:
        assert m % g == 0
        needs = [p**(e+1) for p, k in f.items() if (e := factors(g).get(p, 0)) < k]
        all_lcm = {lcm(s, d) for s in states for d in needs}
        states = {x for x in all_lcm if all(x == y or x % y for y in all_lcm)}
    return states


def split(n, C, a, E, J):
    out = blocks(n, C, a, E, J, True)
    for i in range(3):
        m = gcd(C, pow(a, E, C)-n**i)
        if m > 1:
            out.append((0, i, m, 1))
    assert prod(r[2] for r in out) == gcd(C, pow(a, 3*E*2**J, C)-1)
    assert all(gcd(x[2], y[2]) == 1 for x, y in combinations(out, 2))
    return out


def recover(C, T, seeds):
    # 所有幂只在原模数上算一次。每次分裂按整条素数支撑归组。
    cost = Counter()
    tests = [T]+[T//q**j for q, e in factors(T).items() for j in range(1, e+1)]
    cells = {C: ()}
    for a in seeds:
        cells = {m: (s, T) for m, s in cells.items()}
        for exponent in tests:
            z = pow(a, exponent, C)-1
            cost['square'] += exponent.bit_length()-1
            cost['mul'] += exponent.bit_count()-1
            g = gcd(z, C)
            cost['gcd'] += 1
            if g != 1 and g != C:
                k = (C.bit_length()-1).bit_length()
                g = gcd(C, pow(g, 2**k, C))
                cost['sat_square'] += k
                cost['gcd'] += 1
            new = {}
            for m, (s, v) in cells.items():
                x = gcd(m, g)
                cost['gcd'] += 1
                if x > 1:
                    new[x] = (s, gcd(v, exponent))
                    cost['gcd'] += 1
                if x < m:
                    new[m//x] = (s, 0 if exponent == T else v)
                    cost['div'] += 1
            cells = new
        cells = {m: s+(v,) for m, (s, v) in cells.items()}
    found = set()
    for m, s in cells.items():
        L = lcm(*(v for v in s if v))
        cost['lcm'] += sum(bool(v) for v in s)
        cost['test'] += 1
        if not m % (L+1):
            found.add(L+1)
    return found, cells, cost


def experiment():
    for m in range(2, 125):
        ds = [x for x in range(1, m+1) if not m % x]
        for gs in combinations(ds, 2):
            expect = [x for x in ds if all(g % x for g in gs)]
            assert min(frontier(m, gs), default=None) == min(expect, default=None)
    assert frontier(1519, [7]) == {31, 49}
    assert frontier(49, [7, 7]) == {49}
    assert frontier(91, [7, 13]) == {91}
    assert frontier(7, [1, 1]) == {7}
    print('frontiers ok')
    assert phi(87) % 13 == 0 and phi(87) % 169 and 87**2 % 13 == 3 and positive(87, 169)
    assert all(p % 91 not in [pow(1537, j, 91) for j in range(3)] for p in (29, 53))
    assert pow(6, 3, 7) == 6 and (7-1) % 18
    cg.n, cg.t = 67, 3
    u = (33, 1, 30)
    for m in (7, 49):
        assert cg.act(u, *alpha(67, m)) == (38, 0, 0)
    assert cg.power(u, 7) == (30, 0, 0)
    assert all(x**3*z == 0 for x, z in [(1, 0), (0, 1), (0, 0)])
    print('overlap, phases, direction zero, repeated power, zero product ok')
    count = hi = 0
    for n in range(2, 100):
        C = phi(n)
        if C % 3 == 0:
            C //= 3
        for a, E in product(range(2, 15), [1, 3, 9, 27, 45]):
            for j, i, m, B in split(n, C, a, E, 5):
                count += 1
                if i and j:
                    v = factors(E).get(3, 0)
                    y = pow(a, E//3**v, m)
                    assert (pow(y, 3**v*2**(j-1), m)+n**i) % m == 0
                    for r in factors(m):
                        assert (r-1) % (3**(v+1)*2**j) == 0
                    hi += int(v > 0)
    print('layers,enhanced', count, hi)
    assert gcd(49, 2**6-1) == 7 and gcd(49, 7**6) == 49
    n = 2100014921
    C, T = phi(n)//1009, 3*45045*16
    print('zero + positive', split(n, C, 3, 45045, 4))
    print('raw sample', recover(C, T, [3, 5]))
    # 构造盲测输入。分解仅在生成器之外用于统计。
    targets = (7, 13, 19, 31, 37, 73, 97)
    C = prod(targets)*7*13*103
    T = lcm(*(r-1 for r in targets))
    random = Random(1213)
    for k in (2, 4, 6):
        exact = prod(1-Fraction(1, q**k) for r in targets for q in factors(r-1))
        wins = trials = 0
        for _ in range(1000):
            seeds = []
            while len(seeds) < k:
                a = random.randrange(C)
                trials += 1
                if gcd(a, C) == 1:
                    seeds.append(a)
            found, cells, cost = recover(C, T, seeds)
            assert found <= set(targets)
            wins += len(found) == len(targets)
            for m, s in cells.items():
                for p in factors(m):
                    for a, v in zip(seeds, s):
                        assert (pow(a, T, p) == 1) == bool(v)
                        if v:
                            assert pow(a, v, p) == 1
                            assert all(pow(a, v//q, p) != 1 for q in factors(v))
        print('k,T,C,exact,observed/1000,draws,last-cost', k, T, C, float(exact), wins, trials, cost)


if __name__ == '__main__':
    experiment()
