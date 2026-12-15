import unittest
from random import Random

from .accumulate_race import charge,run
from .half_race import demos
from .packed_race import make,pack,folded
from .shift_race import perm


class AccumulatorTests(unittest.TestCase):
    def verify(self,k,n,x,y,t):
        out = run(k,n,x,y,t)
        self.assertEqual((out.x,out.y,out.mark),(x,y,1))
        self.assertEqual(out.acc,(t+x*y)%((1<<(k*n))-1))
        self.assertEqual(out.steps,charge(k,n))
        self.assertEqual(out.passes,n+3)

    def test_all_small(self):
        for k,n in ((1,2),(1,3),(1,4),(2,2)):
            d = 1<<(k*n)
            for x in range(d):
                for y in range(d-1):
                    for t in range(d):
                        self.verify(k,n,x,y,t)

    def test_random_and_edges(self):
        rng = Random(111)
        for k,n in ((1,47),(2,15),(17,12),(65,19),(129,5)):
            d = 1<<(k*n)
            for t in (0,1,d-1,d-2):
                self.verify(k,n,d-1,0,t)
                self.verify(k,n,d-2,d-2,t)
                self.verify(k,n,1,d-2,t)
            for _ in range(60):
                self.verify(k,n,rng.randrange(d),rng.randrange(d-1),rng.randrange(d))

    def test_chain(self):
        k,n = 4,9
        x,y,t = 215671,129874,37
        d = (1<<(k*n))-1
        for i in range(1,100):
            result = run(k,n,x,y,t)
            self.assertEqual(result.acc,(37+i*x*y)%d)
            x,y,t = result.x,result.y,result.acc

    def test_packed(self):
        for n,plan,word in demos():
            p = make(plan,word)
            k = 3
            w = ((p.w+k-1)//k)*k
            layers = w*plan.h//k
            x = pack(p.x,w)
            for a in p.shifts:
                y = perm(plan.h,a,p.x)
                result = run(k,layers,x,pack(y,w),0)
                self.assertEqual(result.acc,pack(folded(p.x,y,w),w))
                self.assertEqual(result.mark,1)

    def test_clock_and_bounds(self):
        self.assertEqual(charge(16384,117),2760489120)
        self.assertEqual(charge(16384,207),8546898360)
        self.assertEqual(charge(16384,234),10903931076)
        for case in ((0,4,0,1,1),(1,1,0,1,1),(2,2,0,15,0),(2,2,16,0,1),(2,2,1,2,16)):
            with self.assertRaises(ValueError):
                run(*case)


if __name__ == "__main__":
    unittest.main()
