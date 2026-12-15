"""核验四进制拼接、位重障碍及不同证书语义。"""

import os
import unittest
from math import gcd

from .benchmark_lucas_barrier import _pieces, _prove, verify_aux
from .benchmark_lucas_shared import _factors
from .lucas_barrier import match_star, proth_plan, star_lengths, star_plan
from .lucas_stream import StreamPlan
from .test_lucas_flex import reference

LIB = os.environ.get("LUCAS_LIBRARY")


class BarrierTests(unittest.TestCase):
    def test_blocks(self):
        for k in range(1, 18):
            d = (1 << k)+1
            for q in [d, *_factors(d)]:
                w = (q-1).bit_length()
                for r in (0, 5):
                    h = d << r
                    for j in (1, 2, 11, q+1, 3*q+7):
                        if gcd(j, q) != 1:
                            continue
                        for b in (0, 1, 13, 1 << 157, (1 << 93)-1):
                            a = b+j*(h//q)
                            self.assertLessEqual(2*k//w, 2*(a.bit_count()+b.bit_count()))

    def test_star_lengths(self):
        for m in [*range(1, 180), 350, 1024, 2501, 8191]:
            s = star_lengths(m)
            self.assertEqual((s[0], s[-1]), (1, m))
            self.assertLessEqual(len(s)-1, m.bit_length()+m.bit_count()-2)
            for i in range(1, len(s)):
                self.assertIn(s[i]-s[i-1], s[:i])

    def test_star_plan(self):
        for k in range(3, 130, 2):
            for r in (0, 2, k+4):
                p = ((1 << k)+1)//3
                for both in (False, True):
                    qs = sorted({2, 3, p} if both else {2, 3})
                    plan = star_plan(r, k, both=both)
                    self.assertTrue(plan.verify(qs))
                    self.assertEqual(plan.counts, (r+k-1, len(star_lengths(k//2))+1))
                    for a in (-1, 0, 1, 2, 5):
                        self.assertEqual(plan.check(a), reference(plan.modulus-1, qs, a))

    def test_partial(self):
        # 13 为素数。底数 5 通过半指数判据，但阶只有 4，不能通过因子 3 的检查。
        self.assertTrue(proth_plan(1, 1).check(5))
        self.assertFalse(reference(12, [2, 3], 5))
        for r in range(1, 8):
            for k in range(1, r+1):
                p = proth_plan(r, k)
                self.assertTrue(p.verify([2]))
                self.assertEqual(p.counts, (r+k, 1))
                n = p.modulus
                prime = list(_factors(n)) == [n]
                self.assertEqual(any(p.check(a) for a in range(2, n)), prime)

    def test_invalid(self):
        for r, k in ((1, 0), (1, 2), (-1, 5)):
            with self.assertRaises(ValueError):
                proth_plan(r, k)
            with self.assertRaises(ValueError):
                star_plan(r, k)
        with self.assertRaises(ValueError):
            star_lengths(0)
        self.assertIsNone(match_star(513, (3, 19)))
        self.assertIsNone(match_star(33, (11,)))
        self.assertIsNone(match_star(35, (5, 7)))

    def test_aux(self):
        p = ((1 << 19)+1)//3
        cert = {}
        _prove(p, cert, _pieces(19))
        self.assertTrue(verify_aux(p, cert))
        cert[str(p)][0] = 1
        self.assertFalse(verify_aux(p, cert))
        self.assertFalse(verify_aux(9, {"9": [2, [2, 2, 2]]}))

    @unittest.skipUnless(LIB, "需要原生动态库")
    def test_native(self):
        for k in (3, 5, 9, 11, 15, 21, 43, 101, 313, 701):
            p = ((1 << k)+1)//3
            for r in (0, k+5):
                m = ((1 << k)+1) << (r+1)
                for qs in ([2, 3], [2, 3, p]):
                    for compact in (False, True):
                        a = StreamPlan(m, qs, LIB, compact=compact, use_star=False)
                        b = StreamPlan(m, qs, LIB, compact=compact)
                        self.assertTrue(b.export().verify(qs))
                        self.assertLessEqual(b.steps, a.steps)
                        self.assertEqual(b.counts, b.export().counts)
                        bases = [-1, 0, 1, 2, 5]
                        self.assertEqual(b.check(bases), [reference(m, qs, x) for x in bases])
                        self.assertEqual(b.residues(bases),
                                         [[pow(x, e, m+1) for e in b.expected] for x in bases])
        self.assertTrue(b.star)
