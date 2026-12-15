from math import gcd,isqrt
import unittest

from tools.orbit_race import (clean,combined,demos,find,Join,Leaf,local,orbit,
                              period,rem,rotate,verify)
from tools.norm_race import cyclo


def prime(n):
    return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))


class OrbitTests(unittest.TestCase):
    def test_demos(self):
        for n,plan in demos():
            self.assertEqual(verify(n,plan),prime(n))
        self.assertEqual(combined(317,next(demos())[1]),(35,12))

    def test_false_join(self):
        n = 29*31
        a,b = find(n,15),find(n,4)
        self.assertEqual(combined(n,a),(15,2))
        self.assertEqual(combined(n,b),(4,2))
        self.assertTrue(clean(n,60))  # unsound if taken on its own!
        with self.assertRaisesRegex(ValueError,"missing exponent alignment"):
            combined(n,Join(a,b))
        self.assertIsNone(find(n,12))
        self.assertFalse(verify(n,Join(a,b,((3,4,Leaf(12,(1,644,1))),))))

    def test_malformed_bridge(self):
        n = 1019
        a,b = find(n,15),find(n,4)
        c = find(n,12)
        self.assertTrue(verify(n,Join(a,b,((3,4,c),))))
        for tag in ((3,4,a),(4,3,c),(3,4,Leaf(12)),(0,4,c)):
            self.assertFalse(verify(n,Join(a,b,(tag,))))

    def test_leaf_mutations(self):
        w = find(317,7)
        self.assertTrue(local(317,7,w.f))
        self.assertFalse(local(317,7,None))
        for poly in (w.f[:-1],w.f+(1,),w.f[:-1]+(2,),(-1,)+w.f[1:],(0,)+w.f[1:]):
            self.assertFalse(local(317,7,poly))
        self.assertFalse(local(317,1,None))
        self.assertFalse(local(317,317,None))

    def test_permutation(self):
        for n in range(2,34):
            for h in range(2,13):
                if gcd(n,h) != 1:
                    continue
                w = find(n,h)
                if w is None or w.f is None:
                    continue
                d = len(w.f)-1
                expanded = [0]*(n*d+1)
                for i,c in enumerate(w.f):
                    expanded[n*i] = c
                self.assertEqual(rem(n,expanded,w.f),rem(n,rotate(n,h,w.f),w.f))
                self.assertFalse(rem(n,cyclo(h),w.f))

    def test_all_small_factors(self):
        total = 0
        for n in range(2,101):
            for h in range(2,17):
                w = find(n,h)
                if w is None:
                    continue
                total += 1
                for p in range(2,n+1):
                    if n%p==0 and prime(p):
                        self.assertIn(p%h,set(orbit(n,h)))
                if h*h > n:
                    self.assertEqual(verify(n,w),prime(n))
        self.assertGreater(total,200)

    def test_period_control(self):
        self.assertEqual(period(1019,1),1)
        self.assertEqual(list(orbit(1019,60)),[1,59])
        self.assertEqual(list(orbit(317,7)),[1,2,4])
        self.assertTrue(local(317,5,None))
        with self.assertRaises(ValueError):
            period(10,4)

    def test_full_plus(self):
        for p in (3,5,7,11,13,17,23,29,31):
            w = find(p,p+1)
            self.assertIsNotNone(w)
            self.assertEqual(period(p,p+1),2)
            self.assertTrue(verify(p,w))


if __name__ == "__main__":
    unittest.main()
