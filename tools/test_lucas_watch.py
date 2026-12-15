"""检查冗余代表、两个符号、段尾和逐位双栈计数。"""

import random
import unittest

from .lucas_sweep import Trace
from .lucas_watch import SignMonitor, until_sign


class WatchTest(unittest.TestCase):
    def inspect(self, z, n, k):
        columns = (n.bit_length()+k+1)//k
        r = 1 << (k*columns)
        monitor = SignMonitor()
        monitor.start(k, columns, n, 1)
        mask = (1 << k)-1
        for j in reversed(range(columns)):
            monitor.push((z >> (k*j)) & mask, (n >> (k*j)) & mask)
        monitor.finish()
        self.assertEqual(monitor.events, [((r-z) % n == 0, (r+z) % n == 0)])

    def test_redundant(self):
        for n in range(1, 260, 2):
            for z in range(2*n):
                self.inspect(z, n, 5)

    def test_long(self):
        rng = random.Random(1245)
        for k in (5, 6, 8, 17, 64, 512, 16384):
            for cols in (3, 4, 9):
                for n in ((1 << ((cols-1)*k-2))+1, (1 << (cols*k-2))-1,
                          rng.randrange(1 << ((cols-1)*k), 1 << (cols*k-2)) | 1):
                    r = 1 << (k*cols)
                    for z in [0, 2*n-1, rng.randrange(2*n),
                              *(y % n + t*n for y in (r, -r, r+1, -r-1) for t in (0, 1))]:
                        self.inspect(z, n, k)

    def compare(self, n, k, x, limit):
        cols = (n.bit_length()+k+1)//k
        r = 1 << (k*cols)
        y = x*pow(r, -1, n) % n
        expected = []
        for _ in range(limit):
            y = y*y % n
            expected.append((y == 1 % n, y == -1 % n))
            if any(expected[-1]):
                break
        outputs = []
        for separate in (False, True):
            z, events, trace = until_sign(x, n, k, limit, separate=separate)
            outputs.append(z)
            self.assertEqual(events, expected)
            self.assertEqual(z % n, r*y % n)
            count = len(events)
            visits = count*(cols+separate)*((3*k+2)*cols+1)
            self.assertEqual(trace, Trace(visits, visits, visits+count, visits))
        self.assertEqual(*outputs)
        z, events, trace = until_sign(x, n, k, limit, clean=True)
        self.assertEqual((z, events), (outputs[0], expected))
        visits = len(events)*cols*((3*k+2)*cols+1)
        self.assertEqual(trace, Trace(visits, visits, visits+limit, visits))
        return expected

    def test_loop(self):
        outcomes = set()
        for n in (1, 3, 5, 7, 9, 15, 17, 25, 31, 97, 257):
            for x in range(2*n):
                seq = self.compare(n, 5, x, 6)
                outcomes.add(seq[-1])
        self.assertEqual(len(outcomes), 4)

    def test_limits(self):
        n, k = 65537, 5
        r = 1 << 20
        for limit in (1, 14, 15, 16, 31):
            seq = self.compare(n, k, 3*r % n, limit)
            self.assertEqual(len(seq), min(limit, 15))
            self.assertEqual(seq[-1], (False, limit >= 15))
        # 在第一次平方后才检查。起点的负一不会被误当成下一轮结果。
        self.assertEqual(self.compare(n, k, -r % n, 3), [(True, False)])
        self.assertEqual(self.compare(15, k, 0, 4), [(False, False)]*4)

    def test_invalid(self):
        for args in ((4, 2, 7, 1), (5, 4, 3, 1), (5, 1, 31, 1), (5, 1, 4, 1)):
            with self.assertRaises(ValueError):
                SignMonitor().start(*args)

    def test_16384(self):
        n = (1 << 131072)-1
        r = 1 << (16384*9)
        self.assertEqual(self.compare(n, 16384, n+r % n, 3), [(True, False)])


if __name__ == "__main__":
    unittest.main()
