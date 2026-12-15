"""核对可扩展驻留长度、局部恢复、提前命中和控制位余量。"""

import random
import unittest

from .lucas_sweep import Trace, cache_cost, replay
from .lucas_watch import SignMonitor


class HandoffTests(unittest.TestCase):
    def check(self, n, k, cols, x, length, h, *, inspect=False):
        m = SignMonitor(clean=True)
        z, t = replay(x, n, k, cols, length, bridge=True, thin=True, cache=h,
                      monitor=m, inspect_start=inspect, local_clean=True)
        used = len(m.events)
        width = 3*k+2
        whole = width*cols+1
        radix = 1 << (k*cols)
        v = x*pow(radix, -1, n) % n
        if not used:
            self.assertTrue(inspect and v % n in (1, n-1))
            self.assertEqual(z, x)
            self.assertEqual(t, Trace(whole, whole, whole, whole))
            return 0, t.total

        events = []
        for _ in range(length):
            v = v*v % n
            events.append((v == 1, v == n-1))
            if any(events[-1]):
                break
        self.assertEqual(m.events, events)
        self.assertEqual(z % n, radix*v % n)
        self.assertEqual(z, replay(x, n, k, cols, used, bridge=True, cache=h)[0])
        dirty = int(used < length and used*cols % 2 == 1)
        self.assertEqual(m.dirty, bool(dirty))
        moved = ((cols*used+1)//2+dirty)*(width*(cols-h)+1) + inspect*whole
        self.assertEqual(t, Trace(moved+width*h, moved, moved+length, moved+width*h))
        self.assertLessEqual(t.total - 4*inspect*whole, cache_cost(k, cols, length, h))

        full = SignMonitor(clean=True)
        y, old = replay(x, n, k, cols, length, bridge=True, thin=True, cache=h,
                        monitor=full, inspect_start=inspect)
        self.assertEqual((y, full.events), (z, events))
        self.assertEqual(old.total-t.total, 4*width*h*dirty)
        return used, t.total

    def test_cross(self):
        for n, k, cols, v, h, price in [
                (65537, 7, 3, 256, 2, 382),
                ((1 << 20)-1, 5, 5, 1 << 10, 2, 902),
                ((1 << 131072)-1, 16384, 9, 1 << 65536, 2, 8454514),
                ((1 << 131072)-1, 16384, 9, 1 << 65536, 3, 7373126),
                ((1 << 131072)-1, 16384, 9, 1 << 65536, 7, 3047574),
                ((1 << 131072)-1, 16384, 9, 1 << 65536, 8, 1966186)]:
            x = (v << (k*cols)) % n
            self.assertEqual(self.check(n, k, cols, x, 2, h), (1, price))

    def test_all_slots(self):
        rng = random.Random(1616)
        for cols in range(2, 12):
            k = 5
            n = (1 << (k*cols-2))-1
            for x, length in [(0, 4), (4, 1), (n+4, 2), (4, 6),
                              (rng.randrange(2*n), 5), (2*n-1, 3)]:
                previous = None
                for h in range(2, cols+1):
                    used, paid = self.check(n, k, cols, x, length, h)
                    trips = (used*cols+1)//2 + int(used < length and used*cols % 2)
                    if previous is not None:
                        self.assertEqual(previous-paid, (4*trips-2)*(3*k+2))
                    previous = paid

    def test_late(self):
        n = 65537
        for k, cols in [(7, 3), (5, 4)]:
            for hit in range(1, 7):
                v = pow(3, 1 << (15-hit), n)
                x = ((v << (k*cols)) % n)+n
                for length in (hit, hit+1, hit+3):
                    for h in (2, 3):
                        self.assertEqual(self.check(n, k, cols, x, length, h, inspect=True)[0], hit)
            self.assertEqual(self.check(n, k, cols, (1 << (k*cols)) % n,
                                        3, 3, inspect=True)[0], 0)

    def test_contract(self):
        for monitor in (None, SignMonitor()):
            with self.assertRaises(ValueError):
                replay(4, 257, 5, 3, 2, bridge=True, thin=True, cache=3,
                       monitor=monitor, local_clean=True)


if __name__ == "__main__":
    unittest.main()
