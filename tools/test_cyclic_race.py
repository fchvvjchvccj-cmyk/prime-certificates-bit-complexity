import unittest
from random import Random
from .cyclic_race import check, trace_cost, aligned
from .half_race import demos
from .packed_race import make,pack,folded
from .shift_race import perm


class CyclicTests(unittest.TestCase):
    def test_every_small_word(self):
        for k,n in ((1,2),(1,3),(1,4),(2,2)):
            d = 1<<(k*n)
            for x in range(d):
                for y in range(d):
                    for z in range(d-1):
                        result = check(k,n,x,y,z)
                        self.assertEqual(result.answer,x*y%(d-1)==z)
                        self.assertEqual(result.sweeps,n+2)
                        self.assertEqual(result.steps,trace_cost(k,n))

    def test_wrapping(self):
        rng = Random(770)
        for k,n in ((1,33),(4,5),(16,18),(64,9),(128,36)):
            d = 1<<(k*n)
            for i in range(40):
                x,y = (rng.randrange(d),rng.randrange(d))
                if i<5:
                    x,y = [(0,0),(1,d-1),(d-1,d-1),(d-2,d-2),(d-2,2)][i]
                z = x*y%(d-1)
                a = check(k,n,x,y,z)
                b = check(k,n,x,y,(z+1)%(d-1))
                self.assertTrue(a.answer)
                self.assertFalse(b.answer)
                self.assertEqual(a.steps,b.steps)

    def test_shift_vectors(self):
        for n,plan,word in demos():
            p = make(plan,word)
            k = 4
            w = ((p.w+k-1)//k)*k
            layers = w*plan.h//k
            for a in p.shifts:
                v = perm(plan.h,a,p.x)
                target = pack(folded(p.x,v,w),w)
                self.assertTrue(check(k,layers,pack(p.x,w),pack(v,w),target).answer)
                self.assertFalse(check(k,layers,pack(p.x,w),pack(v,w),target^1).answer)

    def test_clocks(self):
        self.assertEqual(aligned(16384,13,65536),(147456,117,2737485045))
        self.assertEqual(aligned(16384,23,65536)[2],8506198845)
        self.assertLess(aligned(16384,26,65536)[2]+158328378,11453802336)
        self.assertGreater(aligned(16384,27,65536)[2]+158328378,11453802336)

    def test_range_required(self):
        for case in ((0,4,1,1,1),(2,1,1,1,1),(2,2,1,2,15),(2,2,16,0,0),(2,2,0,-1,0)):
            with self.assertRaises(ValueError):
                check(*case)


if __name__ == "__main__":
    unittest.main()
