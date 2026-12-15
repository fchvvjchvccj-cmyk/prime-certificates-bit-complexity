import unittest
from math import gcd

from .guarded_race import bill, kill, watch


class SameFrameTests(unittest.TestCase):
    def test_folding(self):
        for k in (1,2,3,5,9,16):
            for m in (1,2,3,5,6,17,73,221,65537):
                for n in (0,1,2,3,4,5,7,59,119,120,121,255,256,321,65537,(1<<181)-1):
                    self.assertEqual(watch(n,m,k),n%m)

    def test_hit_and_miss(self):
        for n in range(128,512,2):
            x = n+1
            self.assertEqual(kill(x,105,7,8),gcd(x,105)>1)
        self.assertFalse(kill(3,105,7,8))
        with self.assertRaises(ValueError):
            kill(131,131,8,8)
        with self.assertRaises(ValueError):
            kill(131,0,8,8)

    def test_exact_hit(self):
        self.assertEqual(bill(),dict(sweep=2949196,fixed_saving=147459800,hit=10868578,
                                     miss_prefix=158328378,verifier_hit=10868579))
        x = 3*((1<<131070)+1)
        self.assertEqual(x.bit_length(),131072)
        self.assertTrue(kill(x,111546435,16384,131072))
        self.assertFalse(kill(111546435*(1<<131045)+1,111546435,16384,131072))


if __name__ == "__main__":
    unittest.main()
