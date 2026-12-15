"""按位验证重复平方、段边界、列标记和两栈成本。"""

import json
import os
import unittest
from pathlib import Path

from .benchmark_lucas_barrier import CASES, reference, verify_aux
from .lucas_barrier import star_plan
from .lucas_flex import LucasPlan
from .lucas_sweep import Trace, check_plan, cost, replay, segments


class SweepTest(unittest.TestCase):
    def compare(self, x, n, k, columns, length):
        r = 1 << (k*columns)
        expected = pow(x*pow(r, -1, n) % n, 1 << length, n)
        outputs = []
        for compact in (False, True):
            z, trace = replay(x, n, k, columns, length, compact=compact)
            self.assertLess(z, 2*n)
            self.assertEqual(z % n, r*expected % n)
            outputs.append(z)
            width = (3 if compact else 4)*k + 1
            visits = length*columns*((width+1)*columns+1)
            self.assertEqual(trace, Trace(visits, visits, visits+length*compact, visits))
            self.assertEqual(trace.total, cost(k, columns, length, compact=compact))
        self.assertEqual(*outputs)

    def test_small(self):
        # 覆盖 1 到 8 位容量的所有分块和所有合法冗余代表。
        for k in range(1, 9):
            for columns in range(1, 8//k+1):
                for n in range(1, (1 << (k*columns))//4+1, 2):
                    for x in range(2*n):
                        self.compare(x, n, k, columns, 3)

    def test_edges(self):
        for k, columns in [(1, 17), (3, 5), (8, 2), (19, 1), (64, 9)]:
            n = (1 << (k*columns-2))-1
            for x in (0, 1, n-1, n, 2*n-1):
                for length in (1, 2, 9):
                    self.compare(x, n, k, columns, length)

    def test_invalid(self):
        for args in [(1, 2, 3, 1, 1), (1, 3, 3, 1, 1), (6, 3, 4, 1, 1),
                     (1, 3, 4, 1, 0), (-1, 3, 4, 1, 1), (0, 1, 0, 1, 1)]:
            with self.assertRaises(ValueError):
                replay(*args)

    def test_boundaries(self):
        plan = LucasPlan(101, ((1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 2)), 3,
                         ((5, 4, 0, -1),))
        self.assertEqual(list(segments(plan)), [(2, 1, 1, 1), (3, 2, 2, 1), (4, 3, 3, 1),
                                                (6, 4, 4, 2), (7, 6, 2, 1)])
        for base in (-1, 0, 1, 2, 5, 31):
            small = star_plan(5, 5)
            self.assertEqual(check_plan(small, base, 4)[0], small.check(base))

    def test_16384(self):
        n = (1 << 131072)-1
        self.compare(2*n-1, n, 16384, 9, 1)
        self.assertEqual(cost(16384, 9, 1), 15925933)
        self.assertEqual(cost(16384, 9, 1, compact=False), 21234348)
        self.assertEqual(15*131072**2//(23*cost(16384, 9, 1)), 703)

    def test_certificates(self):
        # 指定上一轮的辅助证书目录时，一并核验因子素性。
        folder = os.environ.get("LUCAS_AUX_DIR")
        totals = [0]*6
        for k, r, a in CASES:
            plan = star_plan(r, k)
            p = ((1 << k)+1)//3
            if folder:
                cert = json.loads((Path(folder)/f"{k}.json").read_text(encoding="utf-8"))
                self.assertTrue(verify_aux(p, cert["aux"]))
            self.assertTrue(plan.verify([2, 3, p]))
            self.assertTrue(reference(plan.modulus-1, [2, 3, p], a))
            ok, lengths, new = check_plan(plan, a, 512)
            old_ok, old_lengths, old = check_plan(plan, a, 512, compact=False)
            self.assertTrue(ok and old_ok)
            self.assertEqual(lengths, old_lengths)
            self.assertEqual(sum(lengths), plan.counts[0])
            row = [*plan.counts, len(lengths), sum(j > 1 for j in lengths), new, old]
            totals = [x+y for x, y in zip(totals, row)]
        self.assertEqual(totals, [3288, 100, 114, 86, 107076064, 142707976])


if __name__ == "__main__":
    unittest.main()
