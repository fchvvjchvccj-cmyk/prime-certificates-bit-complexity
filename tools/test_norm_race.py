import unittest
from math import gcd, isqrt
from tools.norm_race import (cyclo, coefficients, check, find, fraction,
                             verify, determinant)


class NormTests(unittest.TestCase):
    def test_known(self):
        self.assertEqual(cyclo(1),(-1,1))
        self.assertEqual(cyclo(8),(1,0,0,0,1))
        self.assertEqual(cyclo(9),(1,0,0,1,0,0,1))
        self.assertEqual(cyclo(15),(1,-1,0,1,-1,1,0,-1,1))
        self.assertEqual(determinant([[0,3],[4,1]]),-12)

    def test_single_power(self):
        for h in (2,3,4,5,7,8,9,15,16,21):
            for a in (-3,1,4):
                c,d = coefficients(h,(-a,1))
                phi = cyclo(h)
                self.assertEqual(c,sum(x*a**i for i,x in enumerate(phi)))
                self.assertEqual(d,sum(i*x*a**(i-1) for i,x in enumerate(phi) if i))

    def test_find_and_guard(self):
        for n,h in ((1009,21),(12289,32),(40961,40)):
            f,k = find(n,h,1,trials=1000)
            self.assertIsNotNone(f)
            self.assertTrue(verify(n,{h:f}))
            self.assertLessEqual(k,1000)
            self.assertTrue(all(abs(v)<=1 for v in f))
        self.assertEqual(find(1009,21,1,trials=0), (None,0))

    def test_affine_exist(self):
        for p in (3,5,7,13,17,19,31,43):
            for h in range(1,p):
                if (p-1)%h == 0:
                    f = fraction(p,h)
                    self.assertIsNotNone(f)
                    self.assertLessEqual(max(map(abs,f)), isqrt(p))
                    self.assertTrue(check(p,h,f))

    def test_lcm(self):
        n = 1009
        f = fraction(n,3)
        g = find(n,7,2,trials=200)[0]
        self.assertFalse(verify(n,{7:g}))
        self.assertTrue(verify(n,{3:f,7:g}))

    def test_false_positives(self):
        self.assertEqual(coefficients(4,cyclo(4)),(0,0))
        self.assertFalse(check(15,4,cyclo(4)))
        self.assertFalse(check(7,7,(6,1)))
        self.assertFalse(check(7,4,(1,2)))
        self.assertFalse(verify(13,{}))
        f = find(1649,16,4,trials=8)[0]
        self.assertTrue(check(1649,16,f))
        self.assertFalse(verify(1649,{16:f}))

    def test_small_exhaustive(self):
        for n in range(2,250):
            for h in range(1,9):
                for f in ((1,1),(3,-1,1),(-2,1),(7,5,-3)):
                    if check(n,h,f):
                        for p in (2,3,5,7,11,13):
                            if n%p == 0:
                                self.assertEqual((p-1)%h,0)
                        self.assertEqual(gcd(n,h),1)
                        self.assertEqual((n-1)%h,0)


if __name__ == "__main__":
    unittest.main()
