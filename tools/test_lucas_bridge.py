"""跨平方的逐位重放、真实分段和选中路径预算核对。"""

import random
import unittest

from .benchmark_lucas_barrier import CASES, star_plan
from .lucas_sweep import Trace, check_plan, replay
from .lucas_watch import SignMonitor


class BridgeTests(unittest.TestCase):
    def compare(self, n, k, cols, x, length):
        ref, old = replay(x, n, k, cols, length, depth=2)
        z, trace = replay(x, n, k, cols, length, bridge=True)
        self.assertEqual(z, ref)
        r = 1 << (k*cols)
        logical = x*pow(r, -1, n) % n
        self.assertEqual(z % n, r*pow(logical, 1 << length, n) % n)
        trips = (cols*length+1)//2 if cols > 1 else length
        visits = trips*((3*k+2)*cols+1)
        self.assertEqual(trace, Trace(visits, visits, visits+length, visits))
        gain = (length//2)*((12*k+8)*cols+4) if cols > 1 and cols % 2 else 0
        self.assertEqual(old.total-trace.total, gain)
        return trace.total

    def test_small(self):
        for k in range(1, 9):
            for cols in range(1, 8//k+1):
                for n in range(1, (1 << (k*cols))//4+1, 2):
                    for x in range(2*n):
                        self.compare(n, k, cols, x, 3)

    def test_phases(self):
        rng = random.Random(71)
        for k in (2, 5, 12, 64):
            for cols in range(1, 11):
                n = rng.randrange(1 << (k*cols-2)) | 1
                for length in (1, 2, 4, 5, 8, 11):
                    for x in (0, n, rng.randrange(2*n), 2*n-1):
                        self.compare(n, k, cols, x, length)

    def test_16384(self):
        n = (1 << 131072)-1
        self.assertEqual(self.compare(n, 16384, 9, 2*n-1, 2), 15925934)

    def test_octant(self):
        b, d = 131072, 1769548
        for budget, limit in [(b*b//2, 1078), (11*b*b//20, 1186),
                              (11453802336+49153-166318246-9, 1417)]:
            self.assertLessEqual(((9*limit+1)//2)*d+limit, budget)
            self.assertGreater(((9*(limit+1)+1)//2)*d+limit+1, budget)

    def test_cases(self):
        paid = []
        for k, r, a in CASES:
            plan = star_plan(r, k)
            ok, lengths, bill = check_plan(plan, a, 512, bridge=True)
            self.assertTrue(ok)
            self.assertEqual(sum(lengths), plan.counts[0])
            paid.append(bill)
        self.assertEqual((sum(paid), paid[-1]), (56888528, 41481117))

    def test_contract(self):
        for opts in [dict(depth=3), dict(compact=False), dict(monitor=SignMonitor())]:
            with self.assertRaises(ValueError):
                replay(1, 5, 5, 3, 2, bridge=True, **opts)


if __name__ == "__main__":
    unittest.main()
