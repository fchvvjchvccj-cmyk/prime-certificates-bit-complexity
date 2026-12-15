"""Regression tests for exact retry costs and verifier peak bounds."""

from fractions import Fraction
import random
import unittest

if __package__:
    from .replay_costs import Leaf, gap_data, screen
else:
    from replay_costs import Leaf, gap_data, screen


class ReplayTests(unittest.TestCase):
    def test_retry_boundary(self):
        good = Leaf("0", 2804026, True)
        for f, passes in [(4046, True), (4047, False)]:
            r = screen(2048, [good, Leaf("1", f - 1, False)])
            self.assertEqual(r["success_mass"], "1/2")
            self.assertEqual(r["F"], passes)
            self.assertTrue(r["E"])
            self.assertEqual(Fraction(r["expected"]), 2804027 + f)
            self.assertEqual(Fraction(r["credit"]), Fraction(4047 - f, 2))

    def test_asymmetric_prefix_tree(self):
        # The longer leaves have half the probability of the short leaf.
        items = [Leaf("0", 100, True), Leaf("10", 400, False), Leaf("11", 500, True)]
        r = screen(65, items)
        self.assertEqual(r["success_mass"], "3/4")
        self.assertEqual(Fraction(r["expected"]), Fraction(101 * 2 + 402 + 502, 3))
        self.assertEqual(r["verifier_peak"], 501)
        self.assertTrue(r["F"] and r["E"])

    def test_all_failed_on_nonprime(self):
        r = screen(65, [Leaf("", 100, False)], prime=False)
        self.assertTrue(r["E"])
        self.assertIsNone(r["F"])
        self.assertIsNone(r["expected"])

    def test_strict_verification(self):
        # The rejecting leaf still determines E.
        r = screen(65, [Leaf("0", 68, True), Leaf("1", 2144, False)])
        self.assertFalse(r["E"])
        self.assertFalse(r["F"])

    def test_invalid_profiles(self):
        bad = [
            [], [Leaf("0", 100, True)],
            [Leaf("", 100, True)],
            [Leaf("0", 100, True), Leaf("01", 100, False)],
            [Leaf("0", 100, True), Leaf("0", 100, False)],
            [Leaf("0", 67, True), Leaf("1", 2, False)],
            [Leaf("0", 100, True), Leaf("1", 1, False)],
            [Leaf("0", 100, False), Leaf("1", 100, False)],
            [Leaf("?", 100, True)],
        ]
        for items in bad:
            with self.subTest(items=items), self.assertRaises(ValueError):
                screen(65, items)
        with self.assertRaises(ValueError):
            screen(65, [Leaf("0", 100, True), Leaf("1", 2, False)], prime=False)

    def test_half_mass_gap_suffices(self):
        rng = random.Random(4046)
        for _ in range(100):
            b = rng.randint(65, 4096)
            v = gap_data(b)
            self.assertLessEqual(2 * b, v["gap"] + 125)
            self.assertLessEqual(v["gap"], 2 * b + 4 * (b - 4).bit_length())
            ok = Leaf("0", rng.randint(b + 3, v["V"] - 2), True)
            bad = Leaf("1", rng.randint(2, v["gap"] - 1), False)
            r = screen(b, [ok, bad])
            self.assertTrue(r["F"] and r["E"])


if __name__ == "__main__":
    unittest.main()
