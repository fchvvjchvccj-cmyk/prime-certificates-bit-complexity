"""独立校验窗口转置、跨段配对、逐项上界和原生后端。"""

import os
import random
import unittest
from math import gcd, prod

from .benchmark_lucas_shared import _factors
from .lucas_dictionary import (_choose, _codes, _indexed, _residues, _reverse,
                               plan_dictionary)
from .lucas_flex import _prune, flex_bound, plan_lucas
from .lucas_native import MontgomeryBatch
from .test_lucas_flex import reference


class DictionaryTests(unittest.TestCase):
    def test_transpose(self):
        rng = random.Random(271828)
        groups = [(t, t + 2, 2 * t + 1) for t in range(1, 257)]
        groups.extend(tuple(rng.getrandbits(b) | 1 for _ in range(3))
                      for b in (17, 37, 80, 133, 257, 509, 1024, 2051))
        for targets in groups:
            for adapt in (False, True):
                plans = [_choose(t, adapt) for t in targets]
                for n, (cost, group, digits) in zip(targets, plans):
                    self.assertEqual(sum(d << j for j, d in group), n)
                    self.assertEqual(cost, group[-1][0] + len(group) + len(digits) - 1)
                    known = {1}
                    for d in sorted(digits):
                        x, y = digits[d]
                        self.assertTrue(x in known and y in known and x + y == d)
                        known.add(d)
                    self.assertTrue(all(d in known for j, d in group))
                code = _reverse(plans)
                known = {1}
                for e in sorted(code):
                    x, y = code[e]
                    self.assertTrue(x in known and y in known and x + y == e)
                    known.add(e)
                self.assertTrue(known.issuperset(targets))
                self.assertLessEqual(len(code), max(g[-1][0] for _, g, _ in plans)
                                     + sum(len(g) + len(d) - 1 for _, g, d in plans))

    def test_all_residues(self):
        for m in range(2, 514, 2):
            qs = tuple(_factors(m))
            expect = [reference(m, qs, a) for a in range(m + 1)]
            for mode in ("quick", "compact", "safe"):
                p = plan_dictionary(m, qs, mode=mode)
                self.assertTrue(p.verify(qs))
                old = "fast" if mode == "quick" else mode
                self.assertLessEqual(sum(p.counts), flex_bound(m, qs, old))
                if mode != "quick":
                    b = plan_lucas(m, qs, mode=mode)
                    self.assertLessEqual(sum(p.counts), sum(b.counts))
                    if mode == "safe":
                        self.assertTrue(all(x <= y for x, y in zip(p.counts, b.counts)))
                self.assertEqual([p.check(a) for a in range(m + 1)], expect)

    def test_cross(self):
        odd = (3, 7, 4099, 8191)
        h = 11 * prod(odd)
        hits = 0
        for code, extra in _codes(h, odd, True):
            if extra is None:
                continue
            p, x, b = extra
            j, rem = divmod(x - b, h // p)
            self.assertEqual((rem, gcd(j, p)), (0, 1))
            plan = _prune(code, h, odd, True, extra=extra)
            self.assertTrue(plan.verify((2, *odd)))
            hits += 1
        self.assertGreater(hits, 0)
        for p in (9, 15, 101, 4099):
            for i, y in _residues(p, 367, 32):
                j, r = divmod(p << i, 367)
                self.assertEqual((y, gcd(j, p)), (r, 1))

    def test_weights_and_shapes(self):
        for qs, r in [((2,), 2**72), ((2, 9, 15), 3**41), ((2, 3, 5), 2**63),
                      ((2, 5, 4099, 8191), 27), ((2, 3, 5, 7, 11, 13, 17, 19, 23, 29), 2)]:
            m = r * prod(qs)
            self.assertTrue(_indexed(m, qs[1:]).verify(qs))
            for weights in ((2, 3), (4, 1)):
                old = plan_lucas(m, qs, weights=weights)
                p = plan_dictionary(m, qs, weights=weights)
                self.assertIs(p, plan_dictionary(m, reversed(qs), weights=weights))
                self.assertLessEqual(sum(p.counts), sum(old.counts))
                self.assertLessEqual(sum(x*w for x, w in zip(p.counts, weights)),
                                     sum(x*w for x, w in zip(old.counts, weights)))
                for a in [-13, 0, 1, 3, m, m + 3]:
                    self.assertEqual(p.check(a), reference(m, qs, a))

    def test_quick_fallback(self):
        for qs, r in [((2, 3, 7), 9), ((2, 3, 5, 7, 11, 13, 17, 19), 2**200)]:
            m = prod(qs) * r
            self.assertEqual(plan_dictionary(m, qs, mode="quick"), plan_lucas(m, qs, mode="fast"))

    def test_rejections(self):
        for m, qs in ((3, [2]), (30, [2, 7]), (18, []), (16, [2, 4])):
            with self.assertRaises(ValueError):
                plan_dictionary(m, qs)
        for kw in (dict(mode="bad"), dict(weights=(0, 2))):
            with self.assertRaises(ValueError):
                plan_dictionary(6, [2], **kw)

    @unittest.skipUnless(os.getenv("LUCAS_LIBRARY"), "未指定原生库")
    def test_native(self):
        for m, qs in ((2, [2]), (30, [2, 3, 5]), (2 * 3**480, [2, 3]),
                      (2 * 4099 * 8191, [2, 4099, 8191])):
            for mode in ("quick", "safe", "compact"):
                p = plan_dictionary(m, qs, mode=mode)
                native = MontgomeryBatch(p, os.environ["LUCAS_LIBRARY"])
                ex = [0, 1]
                for i, j in p.parents:
                    ex.append(ex[i] + ex[j])
                bases = [-2, 0, 1, 2, 3, m, m + 1, m + 17]
                for x, row in zip(bases, native.residues(bases, 2)):
                    self.assertEqual(row, {i: pow(x, ex[i], m + 1) for i in row})


if __name__ == "__main__":
    unittest.main()
