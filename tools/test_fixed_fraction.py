from fractions import Fraction
import unittest

from tools.fixed_fraction import estimate, fixed_rate, tenth


class FixedFractionTests(unittest.TestCase):
    def test_tenth(self):
        for k in (16384,16385,20000,2**20):
            for m in (8,9,10,25,100,4095):
                for j in (-2,-1,0,1):
                    b = max(8*k,m*k+j)
                    w = tenth(b,k)
                    self.assertTrue(w["conditional_F"] and w["prime_verifier_fits"])
                    self.assertLess(Fraction(w["sufficient_rate_strict"]),Fraction(1,10))
                    self.assertLess(Fraction(w["necessary_rate_floor"]),Fraction(1,10))
        self.assertEqual(tenth(131072)["worst_expected"],10555106940)

    def test_arbitrarily_small_fixed_rate(self):
        for r in (1,2,3,5,9,99,999,10**5,2**40):
            for b in (None,8*2832*(r+1)+1 if r>=5 else 2**20):
                w = fixed_rate(r,b)
                self.assertLess(w["worst_expected"],w["U"])
                self.assertLess(Fraction(w["necessary_rate_floor"]),
                                Fraction(w["assumed_minimum_rate"]))
                self.assertLess(Fraction(w["sufficient_rate_strict"]),
                                Fraction(w["assumed_minimum_rate"]))

    def test_exact_boundary(self):
        w = tenth(131072)
        s = w["U"]-w["fixed"]
        self.assertFalse(estimate(131072,16384,0,s,0)["conditional_F"])
        self.assertTrue(estimate(131072,16384,0,s-1,0)["conditional_F"])
        self.assertFalse(estimate(131072,16384,9,s//2,s//2)["conditional_F"])
        for args in ((0,None,None),(99,131072,16384),(9,2048,None)):
            with self.assertRaises(ValueError):
                fixed_rate(*args)
