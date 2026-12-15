import unittest
from math import gcd, isqrt

from tools.relation_graph import orbit
from tools.fourth_race import parameters, ratio_size, local, oracle, example


class FourthTests(unittest.TestCase):
    def test_width(self):
        for b in (131072, 131073, 262144, 2**20, 2**27):
            row = parameters(b)
            self.assertLessEqual(row["structural_rows_at_most"], b**3)
            self.assertEqual(row["prime_seed_ceiling"], b*b//12)
        with self.assertRaises(ValueError):
            parameters(131071)

    def test_partial_order(self):
        obj = example()
        self.assertEqual(obj["global_and_local"], (True, True))
        self.assertTrue(obj["finite_ratio_bound"])
        self.assertLess(obj["local_factor"]**3, obj["n"])
        self.assertGreaterEqual(obj["local_factor"]**4, obj["n"])
        f, lab = orbit(1009, obj["local_label"])
        self.assertTrue(local(1009, f, lab))
        self.assertFalse(local(1009, f, {**lab, f: 0}))
        self.assertFalse(local(1009, f, {i: 1 for i in lab}))

    def test_neither_half_suffices(self):
        self.assertEqual(oracle(561, 5, 2), (True, False))
        self.assertEqual(oracle(91, 10, 6), (False, True))
        f, lab = orbit(91, 10)
        self.assertTrue(local(91, f, lab))

    def test_small_composites(self):
        for n in range(4, 650):
            if all(n % j for j in range(2, isqrt(n)+1)):
                continue
            low = isqrt(isqrt(n))
            f = low + (low**4 < n)
            for a in range(2, 12):
                if gcd(a, n) == 1:
                    self.assertNotEqual(oracle(n, a, f), (True, True))

    def test_ratio_boundary(self):
        self.assertTrue(ratio_size(1009, 31, 1))
        self.assertFalse(ratio_size(961, 31, 1))
        self.assertFalse(ratio_size(1009, 31, 2))
        self.assertFalse(ratio_size(1009, 31, 0))


if __name__ == "__main__":
    unittest.main()
