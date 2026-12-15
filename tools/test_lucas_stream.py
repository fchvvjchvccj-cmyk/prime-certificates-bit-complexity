"""从定义逐列验证原生槽位、等价指数、回退分支及显式预算。"""

import ctypes as ct
import os
import random
import unittest
from math import prod
from unittest.mock import patch

from .benchmark_lucas_shared import _factors
from .lucas_flex import flex_bound
from .lucas_stream import StreamPlan, _library, gap_plan, prime_pair_plan
from .test_lucas_flex import reference

LIB = os.environ.get("LUCAS_LIBRARY")


class GapTests(unittest.TestCase):
    def test_prime_pair(self):
        with self.assertRaises(ValueError):
            prime_pair_plan(-1)
        for r in [*range(50), 256, 2048]:
            p = prime_pair_plan(r)
            self.assertTrue(p.verify([2, 17, 19]))
            self.assertEqual(p.counts, (r+7, 3))
            self.assertEqual(p.modulus, (646 << r)+1)
        for r, a in [(0, 5), (4, 3)]:
            self.assertTrue(prime_pair_plan(r).check(a))

    def test_gap(self):
        with self.assertRaises(ValueError):
            gap_plan(0)
        for k in [*range(1, 65), 128, 1024]:
            p = gap_plan(k)
            m = p.modulus - 1
            qs = (2, *(q for q, *_ in p.tests))
            self.assertTrue(p.verify(qs))
            self.assertEqual((4*k, 2), p.counts)
            self.assertEqual((m // qs[-1]).bit_count(), k+1)
            if k <= 8:
                bases = list(range(-2, min(m+1, 600)))
                actual = [p.check(a) for a in bases]
                self.assertEqual(actual, [reference(m, qs, a) for a in bases])
                if k <= 2:
                    self.assertIn(True, actual)


@unittest.skipUnless(LIB, "需要编译原生后端")
class StreamTests(unittest.TestCase):
    def compare(self, m, qs, bases, compact=False):
        p = StreamPlan(m, qs, LIB, compact=compact)
        exported = p.export()
        self.assertTrue(exported.verify(qs))
        self.assertEqual(p.counts, exported.counts)
        self.assertEqual(p.steps, sum(p.counts))
        self.assertLessEqual(p.steps, flex_bound(m, qs, "fast"))
        self.assertLessEqual(p.regs, p.steps + 1)
        self.assertEqual(p.residues(bases),
                         [[pow(a, e, m+1) for e in p.expected] for a in bases])
        self.assertEqual(p.check(bases), [reference(m, qs, a) for a in bases])
        return p

    def test_exhaustive(self):
        for m in range(2, 514, 2):
            self.compare(m, list(_factors(m)), range(m+1))

    def test_pair(self):
        for r in [0, 1, 4, 7, 10, 80, 200]:
            m = 646 << r
            for compact in [False, True]:
                bases = range(m+1) if r <= 1 else range(-2, 35)
                p = self.compare(m, [19, 2, 17], bases, compact)
                self.assertTrue(p.pair)
                self.assertEqual(p.export(), prime_pair_plan(r))

    def test_compact(self):
        for m in range(2, 514, 2):
            self.compare(m, list(_factors(m)), range(m+1), True)
        rng = random.Random(1719)
        variants = shifted = 0
        for i in range(100):
            small = [3, 5, 7, 11][:i % 5]
            large = [rng.getrandbits(rng.randrange(12, 450)) | 2049 for _ in range(i % 3)]
            qs = [2, *small, *large]
            m = prod(qs) * (3**(i+10) if i%2 else 1)
            p = self.compare(m, qs, [-1, 0, 1, 2, rng.randrange(m), m+2], True)
            baseline = StreamPlan(m, qs, LIB)
            if not baseline.fallback:
                self.assertLessEqual(p.steps, baseline.steps)
            variants += p.variant
            shifted += any(p.shifts)
        self.assertGreater(variants, 0)
        self.assertGreater(shifted, 0)

    def test_shapes(self):
        self.compare(2, [2], [])
        for m, qs in [(30 << 94, [5, 3, 2, 5]), (2**16383, [2]),
                      (2*9*15*23, [2, 9, 15]), (2*11*23, [2, 11])]:
            self.compare(m, qs, [-1, 0, 1, 2, m+5])
        for k in [1, 2, 3, 4, 5, 10, 37, 1024]:
            for r, both in [(0, True), (3, False), (45, True)]:
                g = gap_plan(k, r, both=both)
                p = self.compare(g.modulus-1, [2, *(q for q, *_ in g.tests)], [-1, 0, 1, 2, 3])
                self.assertTrue(p.gap)
                self.assertEqual(p.counts, (r+4*k, 2))
                self.assertEqual(p.export(), g)

    def test_random(self):
        rng = random.Random(2031)
        for i in range(140):
            qs = [2, *(rng.getrandbits(rng.randrange(3, 240)) | 3 for _ in range(i % 7))]
            m = prod(qs) * (rng.getrandbits(rng.randrange(1, 800)) or 1)
            self.compare(m, qs, [-2, 0, 1, rng.randrange(m), m+3])
            self.compare(m, qs, [2, 7], True)

    def test_fallback(self):
        with patch.object(_library(LIB), "lucas_compile", return_value=-1):
            for m, qs in [(30 << 90, [2, 3, 5]), (646, [2, 17]), (90, [2, 3, 5])]:
                p = self.compare(m, qs, [-1, 1, 2, 4, 5, 6])
                self.assertTrue(p.fallback)
                self.assertFalse(p.gap)

    def test_invalid(self):
        for m, qs in [(0, []), (4, [2, 4]), (6, [2, 5]), (2**16384, [2]),
                      (prod(range(3, 16, 2))*2, [2, *range(3, 16, 2)])]:
            with self.assertRaises(ValueError):
                StreamPlan(m, qs, LIB)
        lib = _library(LIB)
        arr = ct.c_int * 4
        for i, j, slot in [(1, 2, 1), (0, 1, 1), (1, 1, 3)]:
            self.assertEqual(lib.lucas_lower(1, arr(i, j), 1, arr(slot), arr(), arr()), -1)
        for x, cap in [(0, 2), (7, 1)]:
            self.assertEqual(lib.lucas_compile(1, 1, arr(), bytes([x]), cap,
                                               arr(), arr(), arr()), -1)
        p = StreamPlan(6, [2, 3], LIB)
        p.ops[0] = p.regs
        with self.assertRaises(ArithmeticError):
            p.check([2])
