import unittest
from math import gcd,isqrt
from tools.character_race import (jacobi, signed, supports, short_pair, check_norm,
                                  Joined, Half, Full, inspect, verify, demos,
                                  double, half, period, clean)


def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))


class CharacterTests(unittest.TestCase):
    def test_demos(self):
        for n,graph in demos():
            self.assertEqual(verify(n,graph),prime(n))
        self.assertEqual(short_pair(317,-7),(17,2,1))
        self.assertEqual(inspect(317,half(317,7,-7)),(7,3))
        self.assertEqual(inspect(1019,half(1019,12,3)),(12,2))

    def test_half_certificate(self):
        self.assertTrue(verify(317,Joined(Half(7,-7,3,(17,2,1)),Full(5))))
        for x in (Half(7,-7,1,(17,2,1)),Half(7,7,3,(17,2,1)),Half(7,-7,3,(17,2,2))):
            self.assertFalse(verify(317,Joined(x,Full(5))))
        self.assertFalse(check_norm(21,-3,(0,0,0)))
        self.assertFalse(check_norm(9,-8,(3,3,9)))

    def test_missing_bridge(self):
        n = 437
        self.assertEqual(jacobi(-35,n),1)
        self.assertTrue(clean(n,35))
        self.assertEqual(inspect(n,Full(5)),(5,4))
        self.assertEqual(inspect(n,Full(7)),(7,6))
        self.assertIsNone(short_pair(n,-35))
        self.assertFalse(verify(n,Joined(Full(5),Full(7))))
        self.assertFalse(verify(n,Joined(Full(5),Full(7),(5,-7,(6,7,17)))))

    def test_positive_bridge(self):
        self.assertEqual(inspect(103,double(103,5,7)),(35,12))
        self.assertTrue(verify(103,double(103,5,7)))
        self.assertEqual(inspect(117,double(117,5,7)),(35,12))
        self.assertFalse(verify(117,double(117,5,7)))

    def test_support(self):
        self.assertTrue(supports(12,3))
        self.assertTrue(supports(12,-1))
        self.assertFalse(supports(7,7))
        self.assertTrue(supports(7,-7))
        self.assertFalse(supports(8,0))

    def test_prime_pairs(self):
        count = 0
        for n in range(3,601,2):
            for h,k in ((5,7),(7,11),(11,13),(11,17),(3,5)):
                if gcd(n,h*k)>1 or period(n,h)!=h-1 or period(n,k)!=k-1:
                    continue
                g = double(n,h,k)
                if verify(n,g):
                    self.assertTrue(prime(n))
                if prime(n) and (h*k)**2>n:
                    self.assertTrue(verify(n,g))
                count += 1
        self.assertGreater(count,100)

    def test_character_primes(self):
        count = 0
        for n in range(3,801,2):
            if not prime(n):
                continue
            for h in (3,5,7,11,13,17,19,23,29,31):
                if h==n or 2*period(n,h)!=h-1:
                    continue
                d = signed(h)
                self.assertEqual(jacobi(d,n),1)
                g = half(n,h,d)
                self.assertEqual(inspect(n,g),(h,(h-1)//2))
                self.assertTrue(check_norm(n,d,g.w))
                count += 1
        self.assertGreater(count,100)


if __name__ == "__main__":
    unittest.main()
