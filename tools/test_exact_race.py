from fractions import Fraction
from itertools import product
import unittest

from tools.exact_race import remaining_gain, retry_cost, window


class ExactRaceTest(unittest.TestCase):
    def test_timing_boundary(self):
        for k in (16384,16385,65536,236*1024):
            for b in (8*k,8*k+1,9*k-2,9*k-1,64*k,1001*k-1):
                for c in (0,1,100,b//8):
                    s = window(b,k,c)
                    v = s["H"]+s["continuation_limit"]+1-s["d"]
                    self.assertEqual(v,s["V"]+c)
                    self.assertGreater(v+1,s["V"]+c)
                    self.assertGreaterEqual(s["additional_steps"],0)
                    if s["high_order_route"]:
                        self.assertGreater(Fraction(s["strict_failure_limit"]),Fraction(1,2*b))

    def test_exhaustive_small_trees(self):
        count = 0
        for u,h in ((10,1),(15,6),(11,0),(1,1)):
            for choices in product(product((True,False),(0,1,4,10)),repeat=4):
                cost = retry_cost(u,h,choices)
                self.assertEqual(remaining_gain(u,h,choices)>0,cost is not None and cost<u)
                count += 1
        self.assertEqual(count,16384)

    def test_strict_and_zero(self):
        self.assertEqual(retry_cost(12,1,[(True,7),(False,3)]),12)
        self.assertEqual(remaining_gain(12,1,[(True,7),(False,3)]),0)
        self.assertIsNone(retry_cost(12,1,[(False,0)]))
        self.assertLess(remaining_gain(12,1,[(False,0)]),0)
        with self.assertRaises(ValueError):
            retry_cost(12,1,[(True,0)]*3)

    def test_reference_and_cutoff(self):
        s = window(131072)
        self.assertEqual(s["continuation_limit"],11287533242)
        self.assertEqual(s["additional_steps"],83270731)
        self.assertFalse(window(131072,additive=1)["high_order_route"])
        self.assertTrue(window(131074,additive=1)["high_order_route"])
