import unittest
from dataclasses import replace
from math import gcd,isqrt
from tools.sign_basis import (Basis,Join,Recipe,claim,demo,dual,inspect,verify,valid_stock)
from tools.character_race import jacobi,short_pair,totient,period


class RankTests(unittest.TestCase):
    def test_three_and_four(self):
        for n,h,d,u in ((97,24,(-1,2,-3),(7,13,17)),(409,120,(-1,2,-3,5),(31,61,41,73))):
            stock,basis = demo(n,h,d)
            self.assertEqual(basis.units,u)
            self.assertTrue(verify(n,stock,basis))
            self.assertEqual(inspect(n,stock,basis),(h,period(n,h)))
            self.assertEqual(totient(h),period(n,h)*(1<<len(d)))

    def test_nonunit_and_spoof(self):
        stock,basis = demo(97,24,(-1,2,-3))
        self.assertFalse(claim(97,stock,Recipe((0,),97,97),-1))
        self.assertFalse(claim(97,stock,Recipe((0,0)),1))
        self.assertFalse(claim(97,stock,Recipe((-1,)),-3))
        self.assertFalse(verify(97,stock,replace(basis,units=(7,13,13))))
        self.assertFalse(verify(97,stock,replace(basis,ds=(-1,2,2))))
        self.assertFalse(verify(97,stock,replace(basis,plans=basis.plans[:-1])))
        self.assertFalse(verify(97,stock[:-1]+((-3,(1,1,1)),),basis))

    def test_two_of_three(self):
        stock = tuple((d,short_pair(97,d)) for d in (-1,6))
        self.assertTrue(valid_stock(97,stock))
        self.assertTrue(claim(97,stock,Recipe((0,1)),-6))

    def test_shared_anchor(self):
        # (-1)*2 and (-1)*(-3) generate 2*(-3).
        stock = tuple((d,short_pair(97,d)) for d in (-2,3))
        self.assertTrue(valid_stock(97,stock))
        self.assertTrue(claim(97,stock,Recipe((0,1),1,-1),-6))
        stock = tuple((d,short_pair(97,d)) for d in (-2,-6))
        self.assertTrue(valid_stock(97,stock))
        self.assertTrue(claim(97,stock,Recipe((0,1),1,2),3))

    def test_all_jacobi_positive_can_fail(self):
        stock,basis = demo(121,24,(-1,2,-3))
        self.assertTrue(all(jacobi(d,121)==1 for d in basis.ds))
        self.assertFalse(verify(121,stock,basis))

    def test_joint(self):
        w = ((-35,(6,7,17)),)
        a,b = Basis(5,(),(),()),Basis(7,(),(),())
        self.assertTrue(verify(103,w,Join(a,b,(5,-7,Recipe((0,))))))
        self.assertFalse(verify(103,w,Join(a,b)))

    def test_unit_classes(self):
        for h,d in ((24,(-1,2,-3)),(120,(-1,2,-3,5))):
            us = dual(h,d)
            for j,u in enumerate(us):
                self.assertEqual([jacobi(v,u) for v in d],[-1 if j==i else 1 for i in range(len(d))])
            for n in range(3,400,2):
                if gcd(n,h)>1 or any(jacobi(v,n)!=1 for v in d):
                    continue
                st,g = demo(n,h,d)
                if verify(n,st,g):
                    self.assertTrue(all(n%i for i in range(2,isqrt(n)+1)))


if __name__ == "__main__":
    unittest.main()
