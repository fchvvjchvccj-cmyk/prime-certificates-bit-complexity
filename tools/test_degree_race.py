import unittest
from math import gcd

from .degree_race import (Piece,clean,cyclo,demos,local,middle,pair,period,price,
                          prime,product,quotient,search,verify,zero_test)


class DegreeTests(unittest.TestCase):
    def test_early_stop(self):
        self.assertEqual([(n,h,period(n,h),len(f.left)-1) for n,h,f in demos()],
                         [(37,19,2,4),(47,23,1,3),(5,31,3,9)])
        for n,h,f in demos():
            self.assertTrue(verify(n,h,[f]))
            self.assertGreater(len(f.left)-1,period(n,h))
            self.assertGreater(len(f.right)-1,period(n,h))

    def test_two_partial_cuts(self):
        a,b = pair()
        for f in (a,b):
            self.assertTrue(product(103,13,f))
            self.assertFalse(local(103,13,[f]))
        self.assertFalse(local(103,13,[a,a]))
        self.assertTrue(verify(103,13,(a,b)))
        self.assertTrue(verify(103,13,(b,a)))

    def test_degree_required(self):
        f = Piece((1,13,2,12,2,13,1),(1,39,2,38,2,39,1))
        self.assertTrue(product(51,13,f))
        self.assertTrue(clean(51,13))
        self.assertFalse(verify(51,13,[f]))

    def test_noncyclic_group(self):
        # Phi_8 = X^4+1, so gcd(degree,phi)=2 but 3 is outside {1,7}.
        f = (2,5,1)
        q = (8,10,1)
        self.assertEqual(quotient(15,cyclo(8),f),q)
        self.assertEqual(period(15,8),2)
        self.assertTrue(clean(15,8))
        self.assertFalse(local(15,8,[Piece(f,q)]))

    def test_balance(self):
        for m in range(2,10000):
            k = middle(m)
            self.assertTrue(0<k and 2*k<=m<=2*k+4)
            self.assertEqual(gcd(m,k),1)

    def test_bad_splits(self):
        a,b = pair()
        self.assertFalse(product(103,13,Piece(a.left,b.right)))
        self.assertFalse(product(103,13,Piece(a.left[:-1]+(2,),a.right)))
        self.assertFalse(product(103,13,Piece((103,)+a.left[1:],a.right)))
        self.assertFalse(product(103,13,Piece(a.left+(0,),a.right)))
        self.assertIsNone(zero_test(15,13,[1,3]))
        self.assertIsNone(zero_test(15,13,[]))
        self.assertIsNone(zero_test(13,13,[0,1]))
        with self.assertRaises(ValueError):
            middle(1)

    def test_blind_search(self):
        count = 0
        for n in range(3,200,2):
            for h in (3,5,7,11,13,17):
                data = search(n,h,2)
                if data is not None and verify(n,h,data):
                    self.assertTrue(prime(n))
                    count += 1
        self.assertGreater(count,75)

    def test_cost(self):
        self.assertEqual(price(16384,13,131072),(278528,9733279360))
        self.assertGreater(price(16384,17,131072)[1],11453802336)


if __name__ == "__main__":
    unittest.main()
