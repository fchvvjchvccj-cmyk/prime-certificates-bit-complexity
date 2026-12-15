import unittest
from math import gcd, isqrt

from tools.affine_box import check, cut, exact_collision, profile, word


def prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n) + 1))


def reference(n, x, r, h):
    return (1 < n < h**4 and gcd(n, r) == 1 and
            all(gcd(x * j - r * i, n) == 1
                for j in range(1, h + 1) for i in range(-h, h + 1)))


class AffineBoxTests(unittest.TestCase):
    def test_strict_slack(self):
        for b in range(2048, 18000):
            self.assertGreater(profile(b)["exponent_slack"], 0)
        self.assertEqual(profile(131072)["pairs_more_than"], "2^65536")
        self.assertEqual(profile(2048)["miss_exponent"], 64)
        with self.assertRaises(ValueError):
            profile(2047)

    def test_direct_and_adversarial(self):
        for n in range(2, 3001):
            for w in ((0, 1, 3) if n >= 4 else (0, 1)):
                x, r, h = word(n, w, 16)
                expected = reference(n, x, r, h)
                for batch in (1, 7, h * (h + 1) + 1):
                    self.assertEqual(check(n, x, r, h, batch), expected)
                if expected:
                    self.assertTrue(prime(n))
                if gcd(n, r) == 1 and h < n:
                    witness = exact_collision(n, x, r, h)
                    if witness is not None:
                        j, i = witness
                        self.assertTrue(1 <= j <= h and abs(i) <= h)
                        self.assertEqual((x * j - r * i) % n, 0)
                        self.assertFalse(expected)
                    if prime(n):
                        self.assertEqual(witness is None, expected)

    def test_euclidean_cut(self):
        for n in range(2, 105):
            for h in {0, 1, isqrt(n), n - 1}:
                for x in range(n):
                    expected = any(min(x * j % n, -x * j % n) <= h
                                   for j in range(1, h + 1))
                    self.assertEqual(exact_collision(n, x, 1, h) is not None, expected)

    def test_full_modulus_is_insufficient(self):
        n = 289
        x, r, h = word(n, 0, 16)
        self.assertEqual((x, h, x * pow(r, -1, n) % n), (131, 8, 80))
        self.assertNotEqual(pow(80, 12, n), 1)
        self.assertIsNone(exact_collision(n, x, r, h))
        self.assertEqual(gcd(n, x + 5 * r), 17)
        self.assertFalse(check(n, x, r, h))

    def test_cut_cost_and_boundaries(self):
        self.assertEqual(cut(101, 2, 1, 2), ((1, 2), 0))
        self.assertEqual(cut(101, 7, 1, 2), (None, 1))
        self.assertEqual(cut(101, 0, 1, 0), (None, 0))
        # Consecutive Fibonacci numbers force long strings of unit quotients.
        x, n = 1, 2
        for j in range(2, 800):
            x, n = n, n + x
            h = 1 << (n.bit_length() // 4)
            witness, steps = cut(n, x, 1, h)
            self.assertLessEqual(steps, 2 * h.bit_length())
            if witness is not None:
                q, i = witness
                self.assertTrue(0 < q <= h and abs(i) <= h)
                self.assertEqual((x * q - i) % n, 0)

    def test_restored_parameters(self):
        for b in (2048, 4096, 131072):
            n = (1 << (b - 1)) + 1
            x, r, h = word(n, 0, 16384)
            result, steps = cut(n, x, r, h)
            self.assertLessEqual(steps, 2 * ((b + 3) // 4 + 1))
            if result is not None:
                j, i = result
                self.assertEqual((x * j - r * i) % n, 0)

    def test_invalid(self):
        self.assertFalse(check(1, 7, 1, 4))
        self.assertFalse(check(16, 9, 1, 2))
        self.assertFalse(check(45, 7, 9, 4))
        with self.assertRaises(ValueError):
            exact_collision(25, 3, 5, 4)
        with self.assertRaises(ValueError):
            check(17, 4, 1, 2048)
        with self.assertRaises(ValueError):
            word(39, 50000, 16)


if __name__ == "__main__":
    unittest.main()
