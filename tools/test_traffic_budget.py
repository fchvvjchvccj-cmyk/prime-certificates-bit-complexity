import unittest
from fractions import Fraction

from tools.traffic_budget import thresholds, fraction_at_price


class TrafficBoundsTest(unittest.TestCase):
    def test_floor(self):
        for k in (16384,16385,16401,2**16,10**9):
            for m in (8,9,10,13,32,73,512,4096):
                for offset in (-3,-2,-1,0,1,2,3):
                    b = max(8*k,m*k+offset)
                    row = thresholds(b,k)
                    self.assertLessEqual(Fraction(row["minimum_fixed"]),row["known"])
                    self.assertGreater(Fraction(row["full_strict_fraction"]),Fraction(1,3))
                    self.assertLess(Fraction(row["full_strict_fraction"]),1)
                    self.assertGreater(Fraction(row["compressed_strict_fraction"]),0)

    def test_thresholds(self):
        for k in (16384,16385,236*128,2**20):
            for b in (8*k,8*k+1,9*k-2,9*k-1,9*k,100*k+1):
                row = thresholds(b,k)
                price = b*(b-2)
                for ratio,name in [(Fraction(1),"full"),(Fraction(2,3),"compressed")]:
                    general = fraction_at_price(b,k,price*ratio)
                    self.assertGreaterEqual(general,Fraction(row[name+"_strict_fraction"]))
                signed = price*(1-Fraction(1,2*b))-Fraction(row["mean_strict_upper"])
                self.assertEqual(signed,Fraction(row["high_signed_saving"]))

    def test_timing(self):
        row = thresholds(131072)
        self.assertEqual(row["known"],166318246)
        self.assertGreater(row["full_percent"],34)
        self.assertGreater(row["compressed_percent"],1)
        for args in ((131071,16384),(131072,16383)):
            with self.assertRaises(ValueError):
                thresholds(*args)
        with self.assertRaises(ValueError):
            fraction_at_price(131072,16384,Fraction(0))
