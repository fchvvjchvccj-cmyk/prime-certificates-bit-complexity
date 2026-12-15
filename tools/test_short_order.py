import unittest
from fractions import Fraction
from math import isqrt

from tools.short_order import check_small, fee, parameters, sheet, small_prime


class TestShortOrder(unittest.TestCase):
    def test_fee(self):
        tiers = [(3,18),(5,13),(7,10),(11,8),(17,6),(23,5),(37,4),
                 (67,3),(131,2),(256,1),(257,0)]
        for p in range(2,257):
            charged = next(v for end,v in tiers if p < end)
            self.assertLessEqual(fee(p), charged)
            for e in range(32):
                self.assertLessEqual((e+1)**8, (1 << charged)*p**e)
        self.assertEqual(sum(next(v for end,v in tiers if p < end)
                             for p in range(2,256) if small_prime(p)), 153)

    def test_exponents(self):
        for b in range(2048, 131073):
            d, r, room = parameters(b)
            self.assertGreater(room, 0)
            self.assertLessEqual(2*d+2, b-1)
            self.assertLessEqual(b, 3*r)
        for e in (18,24,32,63,127,255,1024):
            for b in ((1 << e)-1, 1 << e, (1 << e)+1):
                self.assertGreater(parameters(b)[2], 0)

    def test_small_order_products(self):
        pairs = [check_small(p, isqrt(p)) for p in range(5,2000) if small_prime(p)]
        self.assertEqual(len(pairs), 301)
        self.assertGreater(max(k for _,k,_ in pairs), 1)
        self.assertTrue(all(bad**2 <= cap for bad,_,cap in pairs))

    def test_timing(self):
        s = sheet(2048)
        self.assertEqual((s["random_bits"], s["radius"], s["exponent_slack"]), (769,683,29))
        self.assertEqual((s["generator_fixed"],s["verifier_fixed"]), (6406,5638))
        self.assertEqual((s["max_backend"],s["V"]), (2798389,2804028))
        self.assertFalse(sheet(2048,1)["applies"])
        for a in (0,1,64,256,1024,65536):
            row = sheet(2048+2*a, a)
            self.assertTrue(row["applies"])
            self.assertLess(Fraction(row["conditional_expected_upper"]),row["U"])

    def test_preconditions(self):
        for p,h in ((4,2),(13,1),(13,4)):
            with self.assertRaises(ValueError):
                check_small(p,h)
        for b,a in ((2047,0),(2048,-1)):
            with self.assertRaises(ValueError):
                sheet(b,a)
