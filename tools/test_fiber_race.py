import unittest
from tools.fiber_race import (contrast, primitive_obstruction, product_count,
                              reduced, units, powers)


class FiberTests(unittest.TestCase):
    def test_threshold(self):
        for b in range(2048, 24000):
            self.assertGreater(reduced(b)["previous_saving"], 0)
        for b in (131072, 131073, 262144, 10**9):
            self.assertGreater(reduced(b)["product_slack"], 0)
        with self.assertRaises(ValueError):
            reduced(100)

    def test_every_nonzero_step(self):
        cases = 0
        for m in range(4, 45):
            for g in units(m):
                if not primitive_obstruction(m, g):
                    continue
                h = powers(m, g)
                f = contrast(m, g, min(units(m)-h))
                self.assertEqual(f[1], 1)
                for step in range(1, m):
                    for x in range(m):
                        self.assertEqual(sum(f[(x+c*step) % m] for c in range(m)), 0)
                cases += 1
        self.assertGreater(cases, 10)

    def test_nonminimal_counterexample(self):
        f = contrast(15, 1, 2)
        self.assertFalse(primitive_obstruction(15, 1))
        self.assertNotEqual(sum(f[(1+3*c) % 15] for c in range(15)), 0)

    def test_long_moment(self):
        for m, g in [(15, 2), (35, 3), (9, 8)]:
            self.assertTrue(primitive_obstruction(m, g))
            f = contrast(m, g, min(units(m)-powers(m, g)))
            for length in (m//2, m-1, m):
                v = sum(sum(f[(x+c*i) % m] for i in range(1, length+1))**2
                        for x in range(m) for c in range(m))
                self.assertEqual(v, length*m*sum(t*t for t in f))

    def test_two_products(self):
        for t in (1, 21, 128, 256):
            self.assertLessEqual(t**14, (1 << 153)*product_count(t)**8)


if __name__ == "__main__":
    unittest.main()
