from math import gcd, isqrt
from random import Random
import unittest

from tools.offset_relations import (determinant, four, independent, marked,
                                    search, verify, width)


class OffsetTests(unittest.TestCase):
    def test_all_small_coefficients(self):
        for h in range(1, 18):
            for d in range(1, h+1):
                for r in range(-h*h, h*h+1):
                    a, b, c, e = four(h, d, r)
                    self.assertEqual(a+b-c-e, d)
                    self.assertEqual(a*b-c*e, r)
                    self.assertEqual(len({a, b, c, e}), 4)
                    self.assertTrue(0 < min(a, b, c, e) <= max(a, b, c, e) <= 32*h)

    def test_full_size_arithmetic(self):
        rng = Random(9439)
        for b in (2048, 2049, 2050, 4096, 131072):
            w = 1 + 3*b//8
            n = (1 << (b-1)) + rng.getrandbits(b-1)
            for word in (0, (1 << w)-1, rng.getrandbits(w)):
                for folded in (False, True):
                    result = independent(n, word, folded)
                    self.assertLessEqual(result["max_bits"], (b+2)//3 + 7)
                    self.assertTrue(result["center"] + 64*width(n) < n)
                    self.assertTrue(all(len(set(t)) == 4 for t in result["rows"]))

    def test_no_factor_list(self):
        for p in (257, 389, 719, 983, 1009, 1021, 2027, 4007):
            y, k, rows = marked(p, 0), width(p), search(p)
            self.assertIsNotNone(rows)
            self.assertTrue(verify(p, y, k, rows))
            self.assertEqual(abs(determinant(rows)), p-1)
            self.assertFalse(verify(p, y, k, rows[:-1] + rows[:1]))
            self.assertFalse(verify(p, y, k, rows[:2*k-2]))
            self.assertFalse(verify(p, y, k, rows[:-1] + [(0, 1, 2, 3)]))

    def test_same_class_second_word(self):
        for p in (1423, 1709):
            self.assertIsNone(search(p, 0))
            for word in (8, 16, 24):
                rows = search(p, word)
                self.assertIsNotNone(rows)
                self.assertTrue(verify(p, marked(p, word), width(p), rows))

    def test_composites(self):
        for n in (289, 323, 341, 561, 841, 1105, 1729, 2047, 2701):
            self.assertIsNone(search(n))

    def test_interval_implication(self):
        # Small-model test of the arithmetic criterion, independent of the graph search.
        for n in range(15, 600):
            k = width(n)
            p = all(n % i for i in range(2, isqrt(n)+1))
            for y in (1, 2, max(1, n-2*k), n//3):
                unit = all(gcd(n, y+i) == 1 for i in range(2*k))
                powers = {pow(y+i, n-1, n) for i in range(2*k)}
                if isqrt(n)**2 != n and unit and len(powers) == 1:
                    self.assertTrue(p)
                if p and y+2*k <= n:
                    self.assertTrue(unit and len(powers) == 1)

    def test_bad_arguments(self):
        for call in [lambda: four(2, 0, 0), lambda: four(3, 1, 10),
                     lambda: marked(100, 1 << 20), lambda: search(1 << 30),
                     lambda: independent(257, 0)]:
            with self.assertRaises(ValueError):
                call()


if __name__ == "__main__":
    unittest.main()
