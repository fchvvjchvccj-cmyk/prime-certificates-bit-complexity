"""云端回归。含恶意退化点、重因子、投影分布、计时和原逐位内核。"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, prod
from random import Random
import unittest

import lucas_direct as ld
from lucas_direct import ref, N, P, M, H, W
from test_lucas_cubic_share import minors


def representatives(n):
    yield from ((1, x, y) for x, y in product(range(n), repeat=2))
    yield from ((0, 1, x) for x in range(n))
    yield (0, 0, 1)


def standard(u):
    k = pow(next(i for i in u if i), -1, ref.n)
    return tuple(i*k % ref.n for i in u)


def top(u, c, d):
    a, b = ref.power(u, c), ref.sig(ref.power(u, d))
    i = next((j for j in (1, 2) if a[j]), None)
    old = minors(a, b, ref.n)
    hit = i is not None and all((a[i]*b[j]-a[j]*b[i]) % ref.n == 0
                                for j in range(3) if j != i)
    return old, hit


class Direct(unittest.TestCase):
    def tearDown(self):
        ref.n, ref.t = N, 1

    def test_zero(self):
        ref.n, ref.t = 125, 1
        u = (0, 5, 0)
        self.assertEqual(top(u, 3, 2), (True, False))
        self.assertEqual((125 % 19, 125**2 % 19), (11, 7))
        self.assertNotIn(5, (1, 11, 7))
        self.assertNotEqual(u[1], 0)
        self.assertEqual(pow(u[1], 8, 125), 0)
        # 奇非平方且主坐标非零。只验两项子式和普通非零仍然受骗。
        ref.n = 25*3*19
        self.assertEqual(ref.n % 7, 4)
        self.assertTrue(all(p % 7 not in (1, 4, 2) for p in (5, 3, 19)))
        self.assertEqual(top((0, 285, 0), 1, 2), (True, True))
        self.assertEqual(285**2 % ref.n, 0)
        for n in range(2, 120):
            primes = [p for p in range(2, n+1) if n % p == 0 and ref.prime_small(p)]
            for i, j in product(range(-9, 10), repeat=2):
                self.assertEqual(bool(pow(i*j, 1 << (n.bit_length()-1).bit_length(), n)),
                                 any(i % p and j % p for p in primes))

    def test_repeated(self):
        ref.n, ref.t = 67, 3
        u = (33, 1, 30)
        self.assertEqual(ref.power(ref.X, 67), ref.sig(ref.X))
        self.assertEqual(top(u, 1, 2), (True, True))
        self.assertEqual(top(u, 5, 3), (True, True))
        self.assertEqual(standard(ref.power(u, 7)), ref.ONE)
        beta = ref.divide(67, -1, 5, 3)
        tally = Counter(standard(ref.act(s, *beta)) for s in representatives(67))
        self.assertEqual(set(tally.values()), {93})
        self.assertEqual(len(tally), 49)
        good = 0
        for v in tally:
            hit = top(v, 5, 3)[1] and not top(v, 1, 2)[0]
            self.assertEqual(hit, standard(ref.power(v, 7)) != ref.ONE)
            good += hit
        self.assertEqual(good, 42)

    def test_product(self):
        n = 23
        ref.n, ref.t = n, 3
        self.assertEqual(ref.power(ref.X, n), ref.sig(ref.X))
        flags = Counter()
        qs = (7, 79)
        for s in representatives(n):
            vals = []
            for q in qs:
                c, d = ref.eisen(q, n)
                v = ref.act(s, *ref.divide(n, -1, c, d))
                self.assertEqual(top(v, c, d), (True, any(v[1:])))
                vals.append(any(v[1:]))
            flags[tuple(vals)] += 1
        hits = sum(u*v for a, u in flags.items() for b, v in flags.items()
                   if all(i or j for i, j in zip(a, b)))
        self.assertEqual(Fraction(hits, 553**2), prod(1-Fraction(1, q*q) for q in qs))
        for a, b in product(range(-20, 21), repeat=2):
            self.assertEqual((a*a-a*b+b*b) % gcd(553, a+b*n), 0)

    def test_cost(self):
        ref.n, ref.t = N, 1
        self.assertTrue(ld.gate(N))
        self.assertFalse(ld.gate(N-1))
        r = Random(270013)
        seeds = [ld.draw(r) for _ in range(8)]
        g, v = ld.experiment("G", [seeds[4]])
        fix, verify = ld.experiment("G", [seeds[7], seeds[4]])
        self.assertEqual(verify["ticks"], v["ticks"])
        self.assertEqual((v["scalar"], v["bits"], v["sq"], v["mul"]), (427, 9585, 29, 19))
        self.assertEqual((fix["coins"], g["coins"]), (6*H, 3*H))
        self.assertEqual(g["ticks"]+v["ticks"], 183338946439)
        self.assertEqual(v["bits"], 3*len(P)*W)
        self.assertEqual(ld.factor(P), (ld.A, ld.B))
        self.assertEqual(ld.divide_stream(N), ref.divide(N, -1, ld.A, ld.B))
        self.assertEqual(prod(P), M)
        self.assertEqual(min(ld.partition())[1], ld.SINGLE)


if __name__ == "__main__":
    unittest.main()
