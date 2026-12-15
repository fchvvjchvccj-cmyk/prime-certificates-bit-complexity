import unittest
from math import gcd, isqrt
from itertools import combinations
from tools.atom_race import verify, search, attempt, profile, enough


class AtomTests(unittest.TestCase):
    def test_exact_counts(self):
        self.assertTrue(enough(97, 9, 1, 4))
        self.assertFalse(enough(97, 9, 1, 3))
        self.assertFalse(enough(81, 9, 1, 4))
        self.assertFalse(enough(144, 9, 1, 4))
        self.assertTrue(enough(1009, 31, 1, 7))
        self.assertFalse(enough(1009, 31, 1, 6))

    def test_adaptive(self):
        for args, expected in [((97, 4, 9, 1), 8), ((193, 4, 13, 1), 9),
                               ((257, 8, 15, 1), 9), ((1009, 6, 31, 1), 23)]:
            t = search(*args)
            self.assertEqual(t["rows"], expected)
            self.assertTrue(verify(*args, t["values"], t["parent"], t["links"]))
            self.assertFalse(verify(*args, t["values"], {}, t["links"]))
            self.assertFalse(verify(*args, t["values"], t["parent"], {}))

    def test_reuse_1009(self):
        args = (1009, 6, 31, 1)
        t = attempt(*args, 17, extra=0)
        self.assertEqual(t["extra"], 0)
        self.assertEqual(set(t["links"]), {5, 7, 8, 9, 13, 17, 19})
        self.assertTrue(any(x not in t["values"].values() for x in t["links"]))
        self.assertTrue(all(gcd(i, j) == 1 for i, j in combinations(t["links"], 2)))
        self.assertFalse(verify(*args, t["values"], t["parent"], {**t["links"], 4: (4, 126)}))

    def test_adversarial(self):
        for n in range(25, 400):
            if all(n % p for p in range(2, isqrt(n)+1)):
                continue
            for f in range(2, 13):
                if n <= f**4 and not (n-1) % f:
                    for base in (2, 3, 5):
                        self.assertIsNone(attempt(n, f, isqrt(n-1), 1, base, extra=1))

    def test_uniform_budget(self):
        for b in (131072, 131073, 262144):
            row = profile(b)
            self.assertLessEqual(row["max_quota"], row["guaranteed_pool_lower"])
        self.assertEqual(profile(131072)["min_quota"], 42372685)
        with self.assertRaises(ValueError):
            profile(2048)


if __name__ == "__main__":
    unittest.main()
