from itertools import product
from math import gcd
import unittest

from tools.relation_graph import cyclic, determinant, factors, find, network, orbit, trial_prime, verify


class RelationTests(unittest.TestCase):
    def test_cyclic(self):
        for p, d in [(11, 5), (23, 11), (47, 23)]:
            found = find(p)
            self.assertIsNotNone(found)
            xs, edges = found["labels"], found["triples"]
            self.assertTrue(cyclic(p, xs, edges))
            self.assertEqual(abs(determinant(edges)), d)
            self.assertEqual(determinant(edges[1:2] + edges[:1] + edges[2:]),
                             -determinant(edges))
            self.assertTrue(all(len(set(edge)) == 3 for edge in edges))
            self.assertFalse(cyclic(p, [1] * len(xs), edges))
            self.assertFalse(cyclic(p, xs, edges[:-1] + edges[:1]))

    def test_structural_budget(self):
        for f in list(range(1, 4000)) + [65537, 65536, 99_999_989, 100_000_000]:
            pool, edges = network(f)
            self.assertTrue({0, 1, f} <= pool)
            self.assertTrue(all(f // r in pool for r in factors(f)))
            self.assertLessEqual(len(pool), 5 + 5 * (f.bit_length() + 1)**2)
            self.assertLessEqual(len(edges), 6 + 5 * (f.bit_length() + 1)**2)
            self.assertTrue(all(a < b < c and a + b == c and {a, b, c} <= pool
                                for a, b, c in edges))

    def test_every_small_unit(self):
        for n in range(2, 220):
            for x in range(1, n):
                if gcd(n, x) == 1:
                    f, labels = orbit(n, x)
                    expected = trial_prime(n) and f >= 3 and n < (f + 1)**2
                    self.assertEqual(verify(n, f, labels), expected, (n, x, f))

    def test_pseudoprimes(self):
        for n in [25, 49, 121, 169, 289, 341, 561, 1105, 1729, 2047, 2821, 6601, 8911, 41041]:
            for x in [2, 3, 5, 7, 11, 17]:
                if gcd(x, n) == 1:
                    self.assertFalse(verify(n, *orbit(n, x)))

    def test_mutated_units(self):
        f, lab = orbit(47, 2)
        self.assertTrue(verify(47, f, lab))
        for i in lab:
            self.assertFalse(verify(47, f, {**lab, i: 0}))
        self.assertFalse(verify(47, f, {i: 1 for i in lab}))
        self.assertFalse(verify(47, f, {}))

    def test_composite_tiny_tables(self):
        # For n=4, F=3, test every possible assignment even without
        # an assumption that it comes from a multiplicative orbit.
        keys, _ = network(3)
        for vals in product(range(4), repeat=len(keys)):
            self.assertFalse(verify(4, 3, dict(zip(keys, vals))))

    def test_invalid(self):
        for f in [lambda: determinant([]), lambda: determinant([(0, 0, 1)]),
                  lambda: find(99), lambda: orbit(9, 3), lambda: factors(0)]:
            with self.assertRaises(ValueError):
                f()


if __name__ == "__main__":
    unittest.main()
