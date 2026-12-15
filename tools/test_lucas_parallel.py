"""对照装载指令、异常分支和工作区布局。"""

import random
import unittest

from .lucas_parallel import costs, replay
from .lucas_sweep import Trace


class ParallelTests(unittest.TestCase):
    def test_small(self):
        rng = random.Random(1901)
        for k in (1, 3, 8):
            for h in (1, 2, 5):
                for d in (1, 2, 4):
                    for cols in range(max(d, 2), d+4):
                        for r in range(1, cols):
                            f = [rng.getrandbits(k*r) for _ in range(h)]
                            g = [rng.getrandbits(k*cols) for _ in range(h)]
                            ok, t = replay(k, d, cols, r, rng.getrandbits(k*d) | 1,
                                           rng.getrandbits(k*d), f, g)
                            self.assertTrue(ok)
                            self.assertEqual(t.total, costs(k, h, d, cols)[0])
                            self.assertEqual(t.get_b, t.put_b)

    def test_exit(self):
        for count, valid in [(0, True), (2, True), (4, True), (9, True), (3, False)]:
            ok, t = replay(5, 3, 5, 2, 0, 0, [1], [2], actual=count, valid=valid)
            self.assertFalse(ok)
            self.assertEqual(t, Trace(27*count+1, 6*count+1, 0, 0))

    def test_example(self):
        k, h = 16384, 19
        f = [(1 << (7*k))+i for i in range(h)]
        g = [(1 << (11*k))+3*i for i in range(h)]
        ok, t = replay(k, 9, 12, 8, (1 << (8*k))-3, 123, f, g)
        self.assertTrue(ok)
        self.assertEqual(t, Trace(81922*9+1, 16385*9+1, 16385*9+1, 950294*12+1))
        self.assertEqual((t.total, 638597624), costs(k, h, 9, 12))
        self.assertEqual(sum(costs(k, h, 9, 12)), 651033384)

    def test_contract(self):
        for r, g in [(0, [0]), (3, [1]), (1, []), (1, [512])]:
            with self.assertRaises(ValueError):
                replay(3, 2, 3, r, 1, 0, [1], g)


if __name__ == "__main__":
    unittest.main()
