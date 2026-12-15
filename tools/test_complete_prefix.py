from fractions import Fraction
import unittest

from tools.complete_prefix import bounds, dispatch
from tools.short_order import small_prime


class DispatchTest(unittest.TestCase):
    def test_all_small_and_cutoffs(self):
        for cutoff in range(1,14):
            for n in range(1024):
                b = n.bit_length()
                tag,ans,time = dispatch(n,cutoff,(0,1,0,n%2))
                if b < cutoff:
                    self.assertEqual((tag,ans,time),("small",small_prime(n),3*b+2))
                elif n%2 == 0:
                    self.assertEqual((tag,ans,time),("even",False,3*b+2))
                else:
                    self.assertEqual((tag,ans,time),("large odd",None,6*b+3))

    def test_scaled_allowances(self):
        for q in (2,3,8,64,69,70,128,1024,10**6):
            k = max(16384,236*q)
            for m in (8,9,11,64,127):
                for d in (-2,-1,0,1):
                    b = max(m*k+d,8*k)
                    row = bounds(b,k,q)
                    self.assertEqual(Fraction(row["sufficient_slope"]),Fraction(2,3)-Fraction(1,q))
                    self.assertLessEqual(q*row["through_with_dispatch"],b*b)
                    self.assertGreater(row["conditional_verifier_slack"],0)
                    self.assertLessEqual(row["sufficient_steps"]*q+b*b,row["V"]*q)

    def test_reference(self):
        row = bounds(131072)
        self.assertEqual(row["sufficient_slope"],"15/23")
        self.assertEqual(row["through_with_dispatch"],166318246)

    def test_illegal(self):
        for args in ((65536,16384,69),(131072,16384,70),(131072,16383,2),(131072,16384,1)):
            with self.assertRaises(ValueError):
                bounds(*args)
        self.assertEqual(dispatch(2,3),("small",True,8))
        self.assertEqual(dispatch(0,2),("small",False,2))
