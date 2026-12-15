"""低位列驻留的独立模幂对照、逐栈计数和边界。"""

import random
import unittest

from .lucas_sweep import Trace, cache_cost, replay


class CacheTests(unittest.TestCase):
    def compare(self, k, cols, n, x, length, sizes):
        ref, old = replay(x, n, k, cols, length, bridge=True)
        r = 1 << (k*cols)
        self.assertEqual(ref % n, r*pow(x*pow(r, -1, n), 1 << length, n) % n)
        for h in sizes:
            z, paid = replay(x, n, k, cols, length, bridge=True, cache=h)
            if h >= 2:
                self.assertEqual(replay(x, n, k, cols, length, bridge=True, cache=h, thin=True),
                                 (z, paid))
            self.assertEqual(z, ref)
            trips = (cols*length+1)//2
            span = (3*k+2)*h
            v = trips*((3*k+2)*(cols-h)+1)
            self.assertEqual(paid, Trace(v+span, v, v+length, v+span))
            self.assertEqual(old.total-paid.total, (4*trips-2)*span)
            self.assertEqual(paid.total, cache_cost(k, cols, length, h))

    def test_small(self):
        for k in range(1, 4):
            for cols in range(2, 6//k+1):
                for n in range(1, (1 << (k*cols))//4+1, 2):
                    for x in range(2*n):
                        self.compare(k, cols, n, x, 3, range(cols+1))

    def test_odd_even(self):
        rng = random.Random(73)
        for cols in range(2, 12):
            for k in (3, 8, 23):
                n = rng.getrandbits(k*cols-2) | 1
                for length in (1, 2, 5, 8):
                    self.compare(k, cols, n, rng.randrange(2*n), length, range(cols+1))

    def test_large(self):
        n = (1 << 131072)-1
        self.compare(16384, 9, n, 2*n-1, 2, (1, 2, 5, 6, 7, 8, 9))

    def test_six_loaded(self):
        self.assertEqual(cache_cost(16384, 9, 2, 6), 5898518)
        for length, slack in [(4251, 1001672), (4252, -1357738)]:
            left = 11453802336+49153-166318246-2064460-length-1
            self.assertEqual(left-cache_cost(16384, 9, length, 6), slack)

    def test_seven_loaded(self):
        self.assertEqual(cache_cost(16384, 9, 2, 7), 4227282)
        for length, slack in [(6377, 74380), (6378, -1498566)]:
            left = 11453802336+49153-166318246-2064460-length-1
            self.assertEqual(left-cache_cost(16384, 9, length, 7), slack)

    def test_eight_loaded(self):
        self.assertEqual(cache_cost(16384, 9, 2, 8), 2556046)
        for length, slack in [(12754, 45150), (12755, -937952)]:
            left = 11453802336+49153-166318246-2064460-length-1
            self.assertEqual(left-cache_cost(16384, 9, length, 8), slack)

    def test_bad(self):
        for kw in [dict(cache=1), dict(bridge=True, cache=-1), dict(bridge=True, cache=4),
                   dict(bridge=True, cache=1, depth=3)]:
            with self.assertRaises(ValueError):
                replay(1, 5, 5, 3, **kw)
        with self.assertRaises(ValueError):
            replay(1, 5, 5, 1, bridge=True, cache=1)

    def test_thin_contract(self):
        for h in (0, 1, 4):
            with self.assertRaises(ValueError):
                replay(1, 5, 5, 3, bridge=True, cache=h, thin=True)

    def test_thin_boundary(self):
        for cols in (2, 3, 7, 8):
            n = (1 << (5*cols-2))-1
            for x in (0, 1, n-1, n, 2*n-1):
                for length in (1, 2, 3, 10):
                    self.compare(5, cols, n, x, length, (1, 2))

    def test_limits(self):
        for h, limits in [(1, (1213, 1334, 1594, 2029)), (2, (1386, 1525, 1822, 2319)),
                          (3, (1618, 1779, 2126, 2705)), (4, (1941, 2135, 2551, 3246)),
                          (5, (2426, 2669, 3189, 4058)), (6, (3235, 3559, 4252, 5411)),
                          (7, (4853, 5339, 6378, 8117)), (8, (9707, 10678, 12756, 16234))]:
            budgets = (131072**2//2, 11*131072**2//20,
                       11453802336+49153-166318246-1, 902*1769548*9-1)
            for l, b in zip(limits, budgets):
                self.assertLessEqual(cache_cost(16384, 9, l, h), b)
                self.assertGreater(cache_cost(16384, 9, l+1, h), b)


if __name__ == "__main__":
    unittest.main()
