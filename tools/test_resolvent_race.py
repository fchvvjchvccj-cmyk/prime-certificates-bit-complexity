import unittest
from math import gcd
from tools.norm_race import cyclo
from tools.scalar_race import trace_power, pair, marker, scalars
from tools.orbit_race import orbit, Leaf, Join
from tools.resolvent_race import (
    traces, sweep, reconstruct, Nonunit, simple, choices, scaled, find, verify, passes
)


def multiply(a,b,n):
    buf = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            buf[i+j] = (buf[i+j]+x*y)%n
    return tuple(buf)


class ResolventTests(unittest.TestCase):
    def test_trace_identities(self):
        for h in range(2,60):
            self.assertEqual(traces(h),tuple(trace_power(h,i) for i in range(h)))

    def test_integral_descent(self):
        for n in (5,7,9,11,13,19,21,49,121,317,1019):
            for h in range(2,20):
                if gcd(n,h) != 1:
                    continue
                for t in (0,1,19):
                    exact = reconstruct(n,h,t,exact=True)
                    d = len(list(orbit(n,h)))
                    self.assertEqual(d*(len(exact)-1),len(cyclo(h))-1)
                    full = (1,)
                    for _ in range(d):
                        full = multiply(full,exact,n)
                    self.assertEqual(full,pair(n,h,t)[0])
                    if gcd(n,d)==1 and all(gcd(n,j)==1 for j in range(1,len(exact))):
                        self.assertEqual(tuple(x%n for x in exact),reconstruct(n,h,t))
                    else:
                        with self.assertRaises(Nonunit):
                            reconstruct(n,h,t)

    def test_reduction(self):
        for n,h in [(317,7),(1019,12),(1019,15),(1019,20),(53,13)]:
            for t in [0,1,2,3,19,27]:
                self.assertEqual(choices(n,h,t),scalars(n,h,t))
        self.assertEqual(reconstruct(317,7,19),(223,207,1))
        self.assertEqual(choices(317,7,19),[25,85])

    def test_repeated_factor(self):
        self.assertEqual(choices(49,19,1),[6,43])
        self.assertEqual(len(scalars(49,19,1)),14)
        self.assertIn(1,scalars(49,19,1))
        self.assertFalse(passes(49,19,1,1))
        self.assertFalse(simple(1019,(1,1017,1),1))

    def test_failed_pivot(self):
        with self.assertRaises(Nonunit):
            reconstruct(9,13,2)
        self.assertFalse(passes(9,13,2,1))
        self.assertFalse(passes(1019,12,19,1019))

    def test_scaled_and_joint(self):
        self.assertEqual(scaled(317,16384,3,4),192)
        self.assertEqual(scaled(1019,16384,3,4),607)
        for n,h,k in ((317,7,5),(1019,12,20)):
            t = scaled(n,16384,3,4)
            self.assertTrue(verify(n,t,Join(find(n,h,t),find(n,k,t))))
            self.assertEqual(len({scaled(n,16384,z,4) for z in range(16)}),16)
        self.assertFalse(verify(899,19,Join(Leaf(15,212),Leaf(4))))

    def test_cyclic_negative_shift(self):
        self.assertEqual(sweep([2,3,4,5],[1],3),[1,7,9,11])
        self.assertEqual(sweep([2,3,4,5],[1],3,5),[1,2,4,1])
        with self.assertRaises(ValueError):
            scaled(90,4,0,1)

    def test_marker_scaling(self):
        n = 1019
        for k in (4,9,11,14,16384):
            limbs = (n.bit_length()+k+1)//k
            self.assertEqual(scaled(n,k,3,4)*pow(2,k*limbs,n)%n,marker(3,4))


if __name__ == "__main__":
    unittest.main()
