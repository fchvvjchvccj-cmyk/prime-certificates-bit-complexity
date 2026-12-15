"""用未融合机、独立模幂和逐类指令计数核对固定深度流水。"""

import random
import unittest

from .benchmark_lucas_barrier import CASES, star_plan
from .lucas_pair import paired_cost
from .lucas_sweep import Trace, check_plan, replay
from .lucas_watch import SignMonitor


class PairTests(unittest.TestCase):
    def compare(self, k, columns, n, x, length, depths):
        ref, _ = replay(x, n, k, columns, length)
        r = 1 << (k*columns)
        value = x*pow(r, -1, n) % n
        self.assertEqual(ref % n, r*pow(value, 1 << length, n) % n)
        for depth in depths:
            z, trace = replay(x, n, k, columns, length, depth=depth)
            self.assertEqual(z, ref, (k, columns, n, x, depth))
            trips = (columns+depth-1)//depth
            visits = length*trips*((3*k+2)*columns+1)
            self.assertEqual(trace, Trace(visits, visits, visits+length, visits))
            self.assertEqual(trace.total, paired_cost(k, columns, length, depth))

    def test_exhaustive(self):
        for k in range(1, 9):
            for columns in range(1, 8//k+1):
                for n in range(1, (1 << (k*columns))//4+1, 2):
                    for x in range(2*n):
                        self.compare(k, columns, n, x, 3, [2])

    def test_phases(self):
        rng = random.Random(20261213)
        for k in (1, 2, 5, 16, 63):
            for columns in (1, 2, 3, 4, 5, 7, 8, 9, 10, 13):
                if k*columns < 2:
                    continue
                upper = (1 << (k*columns-2))-1
                for n in (max(1, upper), rng.randrange(upper+1) | 1):
                    for x in (0, 2*n-1, rng.randrange(2*n)):
                        self.compare(k, columns, n, x, 2, [1, 2, 3, 4, 7, 14])

    def test_watch(self):
        for k, n in [(5, 17), (5, 257), (5, 65537), (8, 65537), (6, 4095)]:
            columns = (n.bit_length()+k+1)//k
            r = 1 << (k*columns)
            for x in [0, 1, n, n+1, 2*n-1, 3*r % n, r % n, -r % n]:
                for clean in [False, True]:
                    old = SignMonitor(clean=clean)
                    ref, _ = replay(x, n, k, columns, 17, monitor=old)
                    for depth in (2, 3, 4):
                        watcher = SignMonitor(clean=clean)
                        z, trace = replay(x, n, k, columns, 17, monitor=watcher, depth=depth)
                        self.assertEqual((z, watcher.events), (ref, old.events))
                        count = len(old.events)
                        fee = paired_cost(k, columns, count, depth)
                        self.assertEqual(trace.total, fee+(17-count if clean else 0))

    def test_16384(self):
        n = (1 << 131072)-1
        self.compare(16384, 9, n, 2*n-1, 1, [2, 3, 4])
        self.assertEqual(paired_cost(16384, 9, 1), 8847741)
        self.assertEqual(15*131072**2//(23*8847741), 1266)

    def test_cases(self):
        totals = []
        for depth in (2, 3, 4):
            total = 0
            for k, r, a in CASES:
                plan = star_plan(r, k)
                ok, lengths, paid = check_plan(plan, a, 512, depth=depth)
                self.assertTrue(ok)
                self.assertEqual(sum(lengths), plan.counts[0])
                total += paid
            totals.append(total)
        self.assertEqual(totals, [70678148, 43043528, 43043528])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay(1, 3, 2, 2, depth=0)
        with self.assertRaises(ValueError):
            replay(1, 3, 2, 2, compact=False, depth=2)


if __name__ == "__main__":
    unittest.main()
