from math import gcd, isqrt
import unittest

from tools.gap_race import bound, check, primes_up_to
from tools.short_seeds import cycle
from tools.offset_relations import determinant


class GapTests(unittest.TestCase):
    def test_new_width(self):
        for b, k, a in [(2048, 9, 227), (4096, 14, 292), (131072, 74, 1771)]:
            x = bound(b)
            self.assertEqual((x["slots"], x["prime_bits"]), (k, a))
            self.assertGreater(x["exponent_saved"], 0)
        for b in (2047, 63, -1):
            with self.assertRaises(ValueError):
                bound(b)

    def test_rounding(self):
        for b in range(2048, 40000):
            x = bound(b)
            self.assertGreaterEqual(x["gap_slack_bits"], 0)
        for j in range(1, 81):
            for b in (max(2048, 16*j**4), max(2048, 16*j**4+1)):
                self.assertLess(j*bound(b)["prime_bits"], b)

    def test_nonunit_bound(self):
        for n in range(3, 700):
            phi = sum(gcd(i, n) == 1 for i in range(n))
            least = next(j for j in range(2, n+1) if n % j == 0)
            self.assertLessEqual((least-1)*(n-phi), n*n.bit_length())
            if phi != n-1:
                self.assertLessEqual(gcd(phi, n-1), n-1-phi)

    def test_single_determinant(self):
        for p in (43, 73, 79, 83, 97, 101, 127):
            for base in range(2, 20):
                labels, rows = cycle(p, base)
                if check(p, p-1, 1, labels, rows):
                    break
            else:
                self.fail(f"missing reference cycle for {p}")
            self.assertEqual(abs(determinant(rows)), p-1)
            self.assertFalse(check(p, p-1, 1, labels, rows[:1] + rows[:-1]))
            self.assertFalse(check(p, p-1, 2, labels, rows))
            self.assertFalse(check(p, 2, 1, labels, rows))

    def test_composite_rejection(self):
        for n in range(45, 150):
            if all(n % j for j in range(2, isqrt(n)+1)):
                continue
            for base in (2, 3, 5):
                self.assertFalse(check(n, n-1, 1, *cycle(n, base)))

    def test_why_sqrt_is_not_enough(self):
        # 561 is composite. Its units include an element of order
        # 80, which divides 560 and is larger than sqrt(561).
        n = 561
        v, order = 5, 1
        while v != 1 and order < n:
            v, order = v*5 % n, order+1
        self.assertEqual(order, 80)
        self.assertEqual((n-1) % order, 0)
        self.assertGreater(order**2, n)
        self.assertEqual(len(primes_up_to(42)), 13)


if __name__ == "__main__":
    unittest.main()
