"""换帧、起点检测和固定段预算的回归测试。"""

import unittest

from .lucas_focus import K, MASK, Tracker, entry
from .lucas_sweep import cache_cost, replay
from .lucas_watch import SignMonitor


def block(h):
    r = (131071+h-1)//h+1
    return ((1 << (h*r))-1)//((1 << h)-1)


def select(n):
    tracker = Tracker()
    while n:
        tracker.push(n & MASK)
        n >>= K
    return tracker.h, tracker.hit()


class FocusTest(unittest.TestCase):
    def test_bank(self):
        for h in range(2, 362):
            n = block(h)
            self.assertEqual(select(n), (h, True))
            self.assertEqual(select(n + (1 << K)), (h, False))
        self.assertFalse(select(block(362))[1])

    def test_outward_only(self):
        for h in (3, 5, 361):
            n = block(h)
            j, signs, paid = entry(n, 8*((1 << 49153)+7)+3)
            self.assertEqual((j, signs), (h, None))
            self.assertEqual((paid.total, paid.get_b, paid.put_a), (1179686, 0, 0))

    def test_return(self):
        n = (1 << 131072)-1
        r = 1 << (9*K)
        for x in (r % n, -r % n, n + r % n, n + (-r % n), 0, 2*n-1):
            j, signs, paid = entry(n, x)
            self.assertIsNone(j)
            self.assertEqual(signs, ((x-r) % n == 0, (x+r) % n == 0))
            self.assertEqual(paid.total, 2064460)
        for target in range(8):
            x = 8*((1 << 49153)+target)+3
            self.assertEqual(entry(n, x)[1], (False, False))
        with self.assertRaises(ValueError):
            entry(73, 1)

    def test_cross(self):
        n = (1 << 131072)-1
        x = 1 << (65536+K)
        self.assertEqual(entry(n, x)[1], (False, False))
        m = SignMonitor(clean=True)
        _, paid = replay(x, n, K, 9, 2, bridge=True, cache=4, thin=True, monitor=m,
                         local_clean=True)
        self.assertEqual(m.events, [(True, False)])
        self.assertEqual(paid.total, 6291738)
        for clean, expected in [(False, 4423881), (True, 5210350)]:
            m = SignMonitor(clean=clean)
            _, paid = replay(x, n, K, 9, 2, bridge=True, cache=5, thin=True, monitor=m,
                             local_clean=clean)
            self.assertEqual(m.events, [(True, False)])
            self.assertEqual(paid.total, expected)
        _, paid = replay(x, n, K, 9, 2, bridge=True, cache=5, thin=True)
        self.assertEqual(paid.total, 7569754)

    def test_window(self):
        allowance = 11453802336+49153-166318246-2064460-1
        for h, limit in ((3, 2125), (4, 2550), (5, 3188)):
            for j in range(limit-2, limit+3):
                self.assertEqual(j + cache_cost(K, 9, j, h) <= allowance, j <= limit)


if __name__ == "__main__":
    unittest.main()
