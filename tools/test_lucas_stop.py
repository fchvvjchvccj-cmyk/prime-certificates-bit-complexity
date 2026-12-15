"""逐指令核对两列驻留的跨平方提前退出和恢复。"""

import random
import unittest

from .lucas_sweep import Trace, cache_cost, replay
from .lucas_watch import SignMonitor


class StopTests(unittest.TestCase):
    def compare(self, n, k, columns, x, limit, *, clean, inspect=False):
        monitor = SignMonitor(clean=clean)
        z, trace = replay(x, n, k, columns, limit, monitor=monitor, bridge=True,
                          cache=2, thin=True, inspect_start=inspect)
        radix = 1 << (columns*k)
        value = x*pow(radix, -1, n) % n

        def signs(v):
            return (v-1) % n == 0, (v+1) % n == 0

        initial = signs(value) if inspect else None
        self.assertEqual(monitor.initial, initial)
        events = []
        if not inspect or not any(initial):
            for _ in range(limit):
                value = pow(value, 2, n)
                events.append(signs(value))
                if any(events[-1]):
                    break
        self.assertEqual(monitor.events, events)
        self.assertLess(z, 2*n)
        self.assertEqual(z % n, radix*value % n)
        used = len(events)
        dirty = used < limit and bool(used*columns % 2)
        self.assertEqual((monitor.dirty, monitor.more), (dirty, used < limit))
        full = (3*k+2)*columns+1
        prefix = 2*(3*k+2) if used else 0
        high = ((columns*used+1)//2)*((3*k+2)*(columns-2)+1)
        moved = high + (inspect + (dirty and clean))*full
        flags = limit if clean and used else used
        self.assertEqual(trace, Trace(moved+prefix, moved, moved+flags, moved+prefix))
        if used:
            self.assertEqual(z, replay(x, n, k, columns, used)[0])
            self.assertEqual(trace.total, cache_cost(k, columns, used, 2)
                             + (limit-used if clean else 0)
                             + 4*full*(inspect + (dirty and clean)))
        else:
            self.assertEqual(z, x)
        return used, dirty, trace.total

    def test_boundaries(self):
        # 费马素数模 65537 下，3 是原根，可指定首次负一所在的平方次序。
        n = 65537
        for k, cols in [(7, 3), (5, 4)]:
            r = 1 << (k*cols)
            for hit in range(1, 9):
                v = pow(3, 1 << (15-hit), n)
                for limit in (hit, hit+1, hit+5):
                    for clean in (True, False):
                        for x in (r*v % n, r*v % n + n):
                            used, dirty, _ = self.compare(n, k, cols, x, limit, clean=clean)
                            self.assertEqual(used, hit)
                            self.assertEqual(dirty, limit > hit and bool(cols*hit % 2))

    def test_initial_and_miss(self):
        for k, cols, n in [(5, 2, 17), (5, 3, 257), (7, 3, 65537)]:
            for v in (1, -1, 0, 3):
                for clean in (True, False):
                    used, _, _ = self.compare(n, k, cols, (v << (k*cols)) % n, 7,
                                              clean=clean, inspect=True)
                    if abs(v) == 1:
                        self.assertEqual(used, 0)
                    if v == 0:
                        self.assertEqual(used, 7)

    def test_random(self):
        rng = random.Random(1515)
        for cols in range(2, 11):
            for k in (5, 9, 16):
                for _ in range(8):
                    n = rng.randrange(1 << (k*(cols-1)-2), 1 << (k*cols-2)) | 1
                    self.compare(n, k, cols, rng.randrange(2*n), rng.randrange(1, 9),
                                 clean=rng.choice((False, True)), inspect=bool(cols % 2))

    def test_width(self):
        n = (1 << 131072)-1
        for clean in (False, True):
            hit = self.compare(n, 16384, 9, 1 << (65536+16384), 2, clean=clean)
            self.assertEqual(hit, (1, True, 7078197 + clean*1769549))

    def test_contract(self):
        with self.assertRaises(ValueError):
            replay(1, 257, 5, 3, 2, bridge=True, thin=True, cache=2,
                   monitor=SignMonitor(separate=True))
        with self.assertRaises(ValueError):
            replay(1, 257, 5, 3, 2, inspect_start=True)


if __name__ == "__main__":
    unittest.main()
