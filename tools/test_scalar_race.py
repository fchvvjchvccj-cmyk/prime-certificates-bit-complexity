import unittest
from math import gcd
from random import Random
from tools.scalar_race import (trace_power, orbit, marker, probe, pair, characteristic,
                               scalars, find, passes, verify, Join, Leaf, eval_mod, budget)
from tools.norm_race import coefficients, cyclo
from tools.orbit_race import find as polynomial


class ScalarTests(unittest.TestCase):
    def test_small_labels(self):
        self.assertEqual(marker(0,1),19)
        self.assertEqual(marker(1,1),27)
        self.assertEqual(scalars(317,7,19),[25,85])
        for h,count in [(12,2),(20,4),(15,4)]:
            self.assertEqual(len(scalars(1019,h,19)),count)
        self.assertTrue(verify(317,19,Join(find(317,7,19),Leaf(5))))
        self.assertTrue(verify(1019,19,Join(find(1019,12,19),find(1019,20,19))))

    def test_unaligned(self):
        a = find(899,15,19)
        self.assertTrue(passes(899,15,19,a.f))
        self.assertTrue(passes(899,4,19,None))
        self.assertFalse(verify(899,19,Join(a,Leaf(4))))
        self.assertFalse(verify(899,19,Join(a,Leaf(4),((3,4,Leaf(12,354)),))))

    def test_slope_collision(self):
        f,g = pair(1019,12,0)
        self.assertEqual(eval_mod(f,1,1019),0)
        self.assertEqual(eval_mod(g,1,1019),0)
        self.assertEqual(scalars(1019,12,0),[])
        self.assertFalse(passes(1019,12,19,1019))
        self.assertFalse(passes(1019,12,19,-1))
        self.assertFalse(passes(1019,12,19,355))

    def test_newton_trace(self):
        rng = Random(303)
        for h in range(2,13):
            self.assertEqual(trace_power(h,0),len(cyclo(h))-1)
            for _ in range(4):
                f = tuple(rng.randint(-8,8) for _ in range(h))
                P = characteristic(h,f)
                for y in (-10,-1,0,3):
                    phi = list(f)
                    phi[0] -= y
                    a,b = coefficients(h,phi)
                    self.assertEqual(a,sum(c*y**i for i,c in enumerate(P)))
                    self.assertEqual(b,sum(i*c*y**(i-1) for i,c in enumerate(P) if i))

    def test_shifted_coefficient(self):
        for n,h,t in ((317,7,19),(1019,15,19),(899,15,19),(53,13,27)):
            d = len(tuple(orbit(n,h)))
            f,g = pair(n,h,t)
            for c in (0,2,5,17,n-1):
                q = list(probe(n,h,t))
                q[0] -= c
                Z = characteristic(h,q)
                self.assertEqual(eval_mod(f,c,n),Z[0]%n)
                self.assertEqual(eval_mod(g,c,n),Z[d]%n)

    def test_previous_polynomial(self):
        for n,h in ((317,7),(1019,12),(1019,20),(1019,15)):
            old = polynomial(n,h)
            c = eval_mod(old.f,19,n)
            self.assertTrue(passes(n,h,19,c))
            self.assertNotIn(c,scalars(n,h,0))

    def test_full_seed_space(self):
        counts = [len(scalars(317,7,t)) for t in range(317)]
        self.assertEqual(counts.count(2),315)
        self.assertEqual(counts.count(0),2)
        self.assertEqual(len({marker(i,5) for i in range(32)}),32)

    def test_seed_lengths(self):
        self.assertEqual(budget(131072)["loss_power"],86)
        for b in [131072,131073,2**24,2**30,2**32,2**64,2**120]:
            obj = budget(b)
            self.assertLess(2*b,1 << obj["loss_power"])
            self.assertLess(12*(obj["seed"]+4),b)

    def test_small_adversaries(self):
        for n in range(3,60):
            for h in range(2,11):
                if gcd(n,h) != 1:
                    continue
                for t in [0,1,19]:
                    if not scalars(n,h,t):
                        continue
                    choices = set(orbit(n,h))
                    for p in (2,3,5,7,11,13,17,19,23,29):
                        if n%p==0:
                            self.assertIn(p%h,choices)


if __name__ == "__main__":
    unittest.main()
