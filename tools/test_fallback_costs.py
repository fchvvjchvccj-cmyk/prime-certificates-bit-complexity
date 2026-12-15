"""Compare the one-pass bounds to an independent enumeration of the two leaves."""

from fractions import Fraction
import random
import unittest

if __package__:
    from .fallback_costs import compare
    from .replay_costs import Leaf, screen
else:
    from fallback_costs import compare
    from replay_costs import Leaf, screen


class FallbackTests(unittest.TestCase):
    def test_gap_and_equality(self):
        for steps, passed in [(4047, True), (4048, False)]:
            r = compare(2048, 2799000, steps, 5024, 5024, "01")
            self.assertEqual(r["verifier_slack"], 0)
            self.assertEqual(r["E"], True)
            self.assertEqual(r["F"], passed)
            self.assertFalse(r["original_F"])
            self.assertEqual(int(r["saved"]), 2799004)
            self.assertEqual(r["generator_slack"], int(passed) - 1)

    def test_miss_cannot_reset_for_free(self):
        self.assertFalse(compare(2048, 2799000, 4047, 5024, 5025, "01")["F"])
        r = compare(2048, 2799000, 5024, 4047, 4047, "01")
        self.assertTrue(r["F"])
        self.assertEqual(r["max_resumed_steps"], 4047)

    def test_hitting_first(self):
        r = compare(128, 200, 4, 99, 0, "10")
        self.assertEqual(r["successful_certificate"], "0")
        self.assertEqual(r["generator_steps"], 206)
        self.assertEqual(r["saved"], "303")

    def test_no_dominance_claim_on_double_success(self):
        self.assertEqual(compare(65, 100, 102, 100, 0, "11")["saved"], "0")
        self.assertEqual(compare(65, 100, 103, 100, 0, "11")["saved"], "-1/2")
        self.assertEqual(compare(65, 100, 101, 100, 0, "11")["saved"], "1/2")

    def test_composite_still_costs(self):
        r = compare(65, 100, 2050, 5, 25, "00")
        self.assertEqual(r["generator_steps"], 2177)
        self.assertIsNone(r["successful_certificate"])
        self.assertIsNone(r["F"])
        self.assertFalse(r["E"])

    def test_against_replay_tree(self):
        rng = random.Random(2648)
        for _ in range(1000):
            b = rng.randint(65, 4096)
            a = rng.randrange(b + 1, b * b)
            l, r, w = (rng.randrange(b * b) for _ in range(3))
            flags = rng.choice(["00", "10", "01", "11"])
            s = compare(b, a, l, r, w, flags)
            old = screen(b, [Leaf("0", a + l + 2, flags[0] == "1"),
                             Leaf("1", a + r + 2, flags[1] == "1")],
                         prime=flags != "00")
            self.assertEqual(s["original_expected"], old["expected"])
            self.assertEqual(s["original_F"], old["F"])
            self.assertEqual(s["E"], old["E"])
            self.assertEqual(s["original_success_mass"], old["success_mass"])
            if flags == "00":
                continue
            self.assertEqual(Fraction(s["saved"]) + s["generator_steps"],
                             Fraction(old["expected"]))
            if s["E"]:
                allowed = s["gap"] + 1 + s["verifier_slack"]
                self.assertEqual(s["F"], flags[0] == "1" or l + w - max(l, r) <= allowed)
                if flags == "01":
                    same = compare(b, a, l, r, r, flags)
                    self.assertEqual(same["F"], min(l, r) <= allowed)

    def test_bad_profiles(self):
        for args in [(0, 10, 10, 10, 0, "00"), (65, 0, 1, 1, 1, "01"),
                     (65, 90, -1, 1, 0, "10"), (65, 80, 10, 1, 1, "0"),
                     (65, 80, 0, 0, -1, "11")]:
            with self.assertRaises(ValueError):
                compare(*args)


if __name__ == "__main__":
    unittest.main()
