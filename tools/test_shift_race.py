import unittest
from dataclasses import replace
from math import gcd, isqrt
from random import Random

from tools.shift_race import (Packet, clean, convolution, cover, cyclic, demos,
                              from_factor, linear, local, orbit, perm, trial, verify)


class ShiftTests(unittest.TestCase):
    def test_full_index(self):
        n = 917519
        h = 65537
        shifts = cyclic(n,h,3)
        self.assertEqual(shifts,(65536,))
        self.assertTrue(verify(n,linear(n,h,5,shifts)))

    def test_selector(self):
        results = []
        for n,p in demos():
            self.assertIsNotNone(p)
            self.assertTrue(local(n,p))
            results.append((n,verify(n,p)))
        self.assertEqual(results,[(103,True),(389,True),(1543,True),(917519,True),
                                  (317,False),(43,True),(11,True),(101,True)])

    def test_unit_required(self):
        f = (3,0,0,0,0)
        self.assertTrue(clean(9,5))
        self.assertTrue(cover(9,5,(2,)))
        self.assertFalse(any(convolution(9,f,perm(5,2,f))))
        self.assertFalse(verify(9,Packet(5,(2,),f)))
        self.assertFalse(verify(9,Packet(5,(2,),(0,)*5)))

    def test_lost_odd_shift(self):
        n,h = 51,13
        f = (27,1,3,1,1,3,3,3,3,1,1,3,1)
        self.assertEqual(tuple(orbit(n,h)),(1,12))
        self.assertTrue(clean(n,h))
        self.assertEqual(cyclic(n,h,2),(8,4))
        self.assertEqual(perm(h,n%h,f),f)
        self.assertFalse(any(convolution(n,f,perm(h,8,f))))
        self.assertTrue(any(convolution(n,f,perm(h,4,f))))
        self.assertFalse(cover(n,h,(8,)))
        self.assertTrue(cover(n,h,(8,4)))
        self.assertFalse(verify(n,Packet(h,(8,),f)))
        self.assertFalse(verify(n,Packet(h,(8,4),f)))

    def test_power_cover(self):
        for h in (3,5,7,11,13,17,19,23,29,31,37):
            g = next(x for x in range(2,h) if len(tuple(orbit(x,h)))==h-1)
            for x in range(1,h):
                shifts = cyclic(x,h,g)
                self.assertTrue(cover(x,h,shifts))
                for a in shifts:
                    self.assertFalse(cover(x,h,tuple(y for y in shifts if y!=a)))

    def test_small_sieve(self):
        count = 0
        for n in range(3,86,2):
            prime = all(n%i for i in range(2,isqrt(n)+1))
            for h,g in ((3,2),(5,2),(7,3),(11,2),(13,2),(17,3)):
                if gcd(n,h)!=1:
                    continue
                p = trial(n,h,g)
                if p is not None and verify(n,p):
                    self.assertTrue(prime)
                    count += 1
        self.assertGreater(count,30)

    def test_bounds(self):
        p = trial(43,13,2)
        self.assertFalse(verify(43,replace(p,shifts=(0,))))
        self.assertFalse(verify(43,replace(p,shifts=(1,))))
        self.assertFalse(verify(43,replace(p,coeffs=p.coeffs[1:])))
        self.assertFalse(verify(43,replace(p,coeffs=(43,)+p.coeffs[1:])))
        self.assertFalse(verify(43,replace(p,coeffs=(p.coeffs[-1],)+p.coeffs[:-1])))
        with self.assertRaises(ValueError):
            cyclic(43,13,3)
        with self.assertRaises(ValueError):
            from_factor(43,13,(1,1),(2,))
        with self.assertRaises(ValueError):
            convolution(2,(0,1),(0,2))

    def test_packing(self):
        rnd = Random(917519)
        for n in (2,3,17,257,65535,2**128-17):
            for h in (1,2,5,16,31):
                for _ in range(3):
                    x = [rnd.randrange(n) for i in range(h)]
                    y = [rnd.randrange(n) for i in range(h)]
                    ref = tuple(sum(x[i]*y[(j-i)%h] for i in range(h))%n for j in range(h))
                    self.assertEqual(convolution(n,x,y),ref)
                z = (n-1,)*h
                self.assertEqual(convolution(n,z,z),(h%n,)*h)


if __name__ == "__main__":
    unittest.main()
