from math import gcd
import random
import unittest

from .local_slot import equal,price,compare_slots
from .half_race import demos
from .packed_race import make,folded,perm


class LocalTests(unittest.TestCase):
    def test_equal_all_odd(self):
        for n in range(1,18,2):
            for A in (0,1,2,3,6):
                k = max(1,(2*A).bit_length())
                for x in range(n*A+1):
                    for y in range(n*A+1):
                        self.assertEqual(equal(x,y,n,A,k,8),x%n==y%n)

    def test_change_last(self):
        n = 65537
        self.assertTrue(equal(65537,0,n,2,8,3))
        self.assertFalse(equal(1,0,n,2,8,3))
        self.assertFalse(equal(65536,0,n,2,8,3))
        self.assertTrue(equal(0,131074,n,2,8,3))
        with self.assertRaises(ValueError):
            equal(12,0,6,2,8,1)
        with self.assertRaises(ValueError):
            equal(15,0,3,4,3,2)

    def test_combined_ring(self):
        rng = random.Random(113)
        for n in (5,9,13,15,33,51,67,221,2**128+1):
            for h in (5,7,11,13,17):
                if gcd(h,n)!=1:
                    continue
                u = h<<((n.bit_length()+1)//2)
                for _ in range(9):
                    f = [rng.randint(-(u//h),u//h) for _ in range(h-1)]
                    z = [-sum(f)]+f
                    x = tuple(v+u for v in z)
                    a = rng.randrange(1,h)
                    w = (h*(2*u)**2+1).bit_length()
                    c = folded(x,perm(h,a,x),w)
                    ref = all(v%n==h*u*u%n for v in c)
                    for i in (0,1,h-1):
                        self.assertEqual(compare_slots(n,h,x,a,17,12,i),ref)

    def test_half_tables(self):
        for n,plan,w in demos():
            if len(plan.classes) not in (4,8):
                continue
            p = make(plan,w)
            for a in p.shifts:
                for i in range(plan.h):
                    self.assertTrue(compare_slots(n,plan.h,p.x,a,17,2,i))
        self.assertEqual(price(16384,9),1769548)

    def test_coprimality_matters(self):
        # Uniform nonzero residue product with zero total modulo n.
        self.assertEqual(sum([3,3,3])%9,0)
        self.assertNotEqual(3%9,0)
        with self.assertRaises(ValueError):
            compare_slots(9,3,(12,12,12),2,12,3)


if __name__ == "__main__":
    unittest.main()
