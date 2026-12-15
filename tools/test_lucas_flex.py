"""独立核对 Lucas 等价变换、成本上界与原生重放。"""

import os
import unittest
from dataclasses import replace
from math import gcd

from .benchmark_lucas_shared import _factors
from .lucas_flex import flex_bound, plan_lucas
from .lucas_native import MontgomeryBatch
from .lucas_shared_powers import build_chain


def reference(m, factors, a):
    n = m + 1
    return pow(a, m, n) == 1 and all(
        gcd(pow(a, m // q, n) - 1, n) == 1 for q in factors)


class FlexTests(unittest.TestCase):
    def test_all_residues(self):
        for m in range(2, 514, 2):
            qs = list(_factors(m))
            expected = [reference(m, qs, a) for a in range(m + 1)]
            old = build_chain(m, qs, strategy="snow")
            for mode in ("fast", "safe", "compact"):
                plan = plan_lucas(m, qs, mode=mode)
                self.assertTrue(plan.verify(qs))
                self.assertLessEqual(sum(plan.counts), flex_bound(m, qs, mode))
                if mode != "fast":
                    self.assertLess(sum(plan.counts), len(old.parents))
                if mode == "safe":
                    s, t = plan.counts
                    self.assertLess(s, old.squarings)
                    self.assertLessEqual(t, len(old.parents) - old.squarings)
                self.assertEqual([plan.check(a) for a in range(m + 1)], expected, (m, mode))

    def test_shifted_identity(self):
        # 对所有满足半指数条件的底数，独立抽查互素代表元和平移量。
        for m in range(2, 132, 2):
            n, h = m + 1, m // 2
            for a in range(n):
                if pow(a, h, n) != n - 1:
                    continue
                for q in range(3, h + 1, 2):
                    if h % q:
                        continue
                    expected = gcd(pow(a, m // q, n) - 1, n) == 1
                    for j in range(1, q):
                        if gcd(q, j) != 1:
                            continue
                        for b in (0, 1, 7):
                            delta = pow(a, b + j * (h // q), n) - (-1) ** j * pow(a, b, n)
                            self.assertEqual(gcd(delta, n) == 1, expected)

    def test_incomplete_and_composite(self):
        for m, qs in [(180, [2, 9, 5]), (270, [2, 3, 9]), (300, [2, 15]), (340, [2]),
                      (560, [2, 5]), (1728, [2, 3, 3]), (1104, [2, 23])]:
            p = plan_lucas(m, qs, weights=(4, 5))
            self.assertIs(p, plan_lucas(m, reversed(qs), weights=(4, 5)))
            self.assertLessEqual(sum(p.counts), flex_bound(m, qs))
            for a in range(-2, m + 3):
                self.assertEqual(p.check(a), reference(m, qs, a))

    def test_improvement_and_tampering(self):
        qs = [2, 3, 5]
        p = plan_lucas(30, qs)
        self.assertEqual(sum(p.counts), 5)
        self.assertTrue(any(b for _, _, b, _ in p.tests))
        self.assertFalse(replace(p, tests=p.tests[:-1]).verify(qs))
        q, i, b, s = p.tests[-1]
        for test in ((q, i, b, -s), (q, i, i, 1), (q, -1, b, s), (q, p.half, 0, -1)):
            self.assertFalse(replace(p, tests=p.tests[:-1] + (test,)).verify(qs))
        self.assertFalse(replace(p, parents=((2, 1),) + p.parents[1:]).verify(qs))
        self.assertFalse(replace(p, half=0).verify(qs))

    def test_optimal_family(self):
        for k in (*range(32), 255, 1023, 2047):
            m = 30 << k
            for mode in ("compact", "fast"):
                p = plan_lucas(m, [2, 3, 5], mode=mode)
                self.assertEqual(p.counts, (k + 3, 2))
                for a in (2, 3, -7):
                    self.assertEqual(p.check(a), reference(m, [2, 3, 5], a))

    def test_rejections(self):
        for m, qs in [(2, []), (30, [3]), (6, [2, 5]), (8, [2, 4]), (0, [2]), (3, [2])]:
            with self.assertRaises(ValueError):
                plan_lucas(m, qs)
        for kw in (dict(mode="unknown"), dict(weights=(0, 1))):
            with self.assertRaises(ValueError):
                plan_lucas(6, [2], **kw)

    @unittest.skipUnless(os.getenv("LUCAS_LIBRARY"), "未指定原生库")
    def test_montgomery(self):
        for m in [*range(2, 202, 2), 340, 560, 1104, 2 ** 512, 2 * 3 ** 1400]:
            qs = list(_factors(m)) if m < 2000 else ([2, 3] if m % 3 == 0 else [2])
            plan = plan_lucas(m, qs)
            native = MontgomeryBatch(plan, os.environ["LUCAS_LIBRARY"])
            exps = [0, 1]
            for i, j in plan.parents:
                exps.append(exps[i] + exps[j])
            bases = [-11, 0, 1, 2, 3, m, m + 1, m * m + 3, -m - 9]
            for threads in (1, 2, 4):
                self.assertEqual(native.check([], threads), [])
                self.assertEqual(native.check(bases, threads), [reference(m, qs, a) for a in bases])
                for a, row in zip(bases, native.residues(bases, threads)):
                    self.assertEqual(row, {i: pow(a, exps[i], m + 1) for i in row})


if __name__ == "__main__":
    unittest.main()
