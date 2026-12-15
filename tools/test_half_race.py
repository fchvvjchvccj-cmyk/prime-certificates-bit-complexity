import unittest
from math import gcd, isqrt

from tools.half_race import demos, eliminate, layout, matrix, shorten
from tools.orbit_race import find
from tools.shift_race import cover, local, verify, orbit, prime_divisors


class HalfTests(unittest.TestCase):
    def test_complete_examples(self):
        for n,plan,w in demos():
            self.assertIsNotNone(w)
            packet = plan.packet(n,w)
            self.assertTrue(verify(n,packet))
            self.assertEqual(sum(packet.coeffs)%n,0)
            self.assertTrue(all(abs(c)<plan.bound for c in w))
            self.assertLessEqual(len(plan.shifts),len(list(prime_divisors(len(plan.classes)))))
            rows = matrix(n,plan,find(n,plan.h).f)
            for row in rows:
                self.assertEqual(sum(x*y for x,y in zip(w,row))%n,0)

    def test_cyclic_counts(self):
        for h in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,97):
            g = next(x for x in range(2,h) if len(tuple(orbit(x,h)))==h-1)
            for n in range(4,2*h+2):
                if gcd(n,h)!=1:
                    continue
                plan = layout(n,h,g)
                m = len(plan.classes)
                self.assertTrue(cover(n,h,plan.shifts))
                self.assertEqual(sorted(u for row in plan.classes for u in row),list(range(1,h)))
                self.assertGreaterEqual(3*plan.gap,m)
                self.assertTrue(all(plan.gap<=j and j+plan.gap<=m for j in plan.jumps))
                self.assertGreater(plan.bound**m,n**(m-plan.gap))
                self.assertLessEqual(plan.bound,n)
                if m>1 and m & (m-1)==0:
                    self.assertEqual(plan.bound,isqrt(n)+1)
                    self.assertEqual(plan.gap*2,m)
                    self.assertEqual(plan.jumps,(m//2,))

    def test_compressed_binary(self):
        plan = layout(67,17,3)
        self.assertEqual(plan.bound,9)
        w = (5,1,6,-4,0,1,-2,6)
        self.assertTrue(local(67,plan.packet(67,w)))
        self.assertFalse(local(67,plan.packet(67,(6,)+w[1:])))
        self.assertFalse(local(67,plan.packet(67,(0,)*8)))

    def test_rejections(self):
        plan = layout(29,13,2)
        self.assertIsNone(eliminate(15,[[3,1]],2))
        self.assertIsNone(shorten(29,plan,find(29,13).f,limit=1))
        with self.assertRaises(ValueError):
            plan.packet(29,(1,1,2))
        with self.assertRaises(ValueError):
            plan.packet(29,(-6,2,3,4))
        with self.assertRaises(ValueError):
            layout(5,21,2)
        with self.assertRaises(ValueError):
            matrix(29,plan,(1,1))


if __name__ == "__main__":
    unittest.main()
