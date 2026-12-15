import unittest
from math import gcd
from tools.character_race import demos, inspect
from tools.orbit_bound import covers, gate, joint_exponent, local_index, lower_bits
from tools.sign_basis import demo, verify


class OrbitBoundTests(unittest.TestCase):
    def test_pruning(self):
        self.assertEqual(lower_bits(131072, 2), 32748)
        self.assertEqual(lower_bits(131072, 2, 65537), 32748)
        self.assertEqual(lower_bits(131072, 364), 168)
        self.assertTrue(gate(131072, 364))
        self.assertFalse(gate(131072, 366))
        self.assertIsNone(lower_bits(131071, 2))
        self.assertIsNone(lower_bits(131072, 3))
        self.assertIsNone(lower_bits(131072, 0))
        with self.assertRaises(ValueError):
            lower_bits(131072, 2, 65535)

    def test_scalar(self):
        for n in range(3, 145, 2):
            for h in range(2, 70):
                if gcd(n, h) == 1:
                    i = local_index(n, h)
                    self.assertTrue(covers(n, h, i))
                    self.assertTrue(covers(n, h, joint_exponent([i])))

    def test_mixed_indices(self):
        # n = 1 mod 35 has period 1 at both factors.
        n = 71
        indices = [local_index(n, h) for h in (5, 7)]
        self.assertEqual(indices, [4, 6])
        self.assertFalse(covers(n, 35, max(indices)))
        self.assertEqual(joint_exponent(indices), 12)
        self.assertTrue(covers(n, 35, joint_exponent(indices)))

    def test_cross_condition(self):
        # Both leaf indices are 1, but an additional overlap of order 4 occurs.
        n = 7
        self.assertEqual([local_index(n, h) for h in (5, 13, 65)], [1, 1, 4])
        self.assertFalse(covers(n, 65, 2))
        self.assertTrue(covers(n, 65, joint_exponent([1, 1, 4])))

    def test_basis(self):
        for n, h, d in [(97, 24, (-1, 2, -3)), (409, 120, (-1, 2, -3, 5))]:
            stock, plan = demo(n, h, d)
            self.assertTrue(verify(n, stock, plan))
            self.assertEqual(local_index(n, h), 2**len(d))
            self.assertTrue(covers(n, h, joint_exponent()))

    def test_character(self):
        for n, graph in demos():
            try:
                h, _ = inspect(n, graph)
            except ValueError:
                continue
            self.assertTrue(covers(n, h, 2))

    def test_domain(self):
        for i in (0, -2, 3.5):
            with self.assertRaises(ValueError):
                joint_exponent([i])
        for n, h in ((15, 5), (3, 1), (3, 0)):
            with self.assertRaises(ValueError):
                local_index(n, h)
            self.assertFalse(covers(n, h, 2))


if __name__ == "__main__":
    unittest.main()
