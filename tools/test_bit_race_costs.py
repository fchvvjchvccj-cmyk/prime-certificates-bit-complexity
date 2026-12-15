import unittest
from fractions import Fraction

if __package__:
    from .bit_race_costs import costs, generation_passes
else:
    from bit_race_costs import costs, generation_passes


class ThresholdTests(unittest.TestCase):
    def test_cutoff_and_new_level(self):
        self.assertEqual(costs(64), (0, 0, []))
        self.assertEqual(costs(65), (2210, 2145, [34]))
        self.assertEqual(costs(125), (8000, 7875, [64]))
        self.assertEqual(costs(126), (10400, 10209, [65, 34]))
        self.assertEqual(costs(2048)[:2], (2808074, 2804028))

    def test_against_all_choices(self):
        # Independent dynamic program over every legal first step.
        U, V = [0] * 65, [0] * 65
        for b in range(65, 513):
            legal = range(b // 2 + 2, b)
            U.append(min(b * j + U[j] for j in legal))
            V.append(min(b * (j - 1) + V[j] for j in legal))
            self.assertEqual(costs(b)[:2], (U[b], V[b]))

    def test_retry_and_strictness(self):
        self.assertTrue(generation_passes(2210, Fraction(1104), Fraction(1, 2)))
        self.assertFalse(generation_passes(2210, Fraction(1105), Fraction(1, 2)))
        self.assertTrue(generation_passes(2210, Fraction(1105) - Fraction(1, 10**30),
                                          Fraction(1, 2)))
        self.assertFalse(generation_passes(2210, Fraction(1104), Fraction(1, 4)))

    def test_bad_inputs(self):
        with self.assertRaises(ValueError):
            costs(-1)
        for a, s in [(0, 0), (-1, 1), (1, 2)]:
            with self.assertRaises(ValueError):
                generation_passes(2210, Fraction(a), Fraction(s))


if __name__ == "__main__":
    unittest.main()
