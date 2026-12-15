import unittest
from math import prod
from random import Random
from tools.digit_race import build, inspect, value
from tools.lifting_race import (
    verify, power_two_local, global_test, roots, uncovered, lift,
    normalized, multiple, disc, seeds, fixtures, large,
)


class LiftTests(unittest.TestCase):
    def test_simple_and_multiple(self):
        rng = Random(33721)
        for _ in range(700):
            c = [rng.randint(-22,22) for _ in range(rng.choice((2,3)))]
            c.append(rng.choice((-7,-1,1,5)))
            expected = [x for x in range(1,81) if value(c,x) == 0]
            for trial in (1,6,37):
                actual,(m,count,rounds) = roots(c,80,trial)
                self.assertEqual(actual,expected)
                self.assertLessEqual(count,3)
                self.assertLessEqual(rounds,(80).bit_length().bit_length())

    def test_double_triple_cases(self):
        for a in range(-3,7):
            for b in range(-3,7):
                # (X-a)^2 (X-b), including a=b.
                c = (-a*a*b,a*a+2*a*b,-2*a-b,1)
                self.assertEqual(disc(c),0)
                self.assertTrue({a,b}.intersection(range(1,7)) <= multiple(c))
                self.assertEqual(roots(c,10,1)[0],sorted({a,b}.intersection(range(1,7))))
        self.assertEqual(roots((4,-4,1),5,1)[0],[2])
        self.assertEqual(roots((-4,12,-12,4),5,1)[0],[1])
        self.assertEqual(roots((1,-4,4),8,1)[0],[])

    def test_avoidance(self):
        n = prod(range(1,280))
        self.assertEqual(uncovered(n),281)
        self.assertEqual(uncovered(-n),281)
        with self.assertRaises(ValueError):
            uncovered(0)

    def test_raw_jumps(self):
        z = (1 << 512)+49
        p = (-z*(z+1),1,1)
        for q in (2,4,8,16):
            seq = seeds(p,q)
            actual = {lift(p,q,r,a,z)[0] for r,a in seq}
            self.assertIn(z,actual)
        with self.assertRaises(ValueError):
            lift(p,2,0,0,z)
        with self.assertRaises(ValueError):
            seeds((0,0,1),2)
        with self.assertRaises(ValueError):
            normalized((1,0,0))

    def test_alternative_to_fences(self):
        rng = Random(1923)
        for _ in range(300):
            f = 1 << rng.randrange(20,45)
            n = f*rng.randrange(1,3*f*f)+1
            s,t,points,_ = build(n,f)
            old = inspect(n,f,s,t,points)
            new = global_test(n,f)[0]
            self.assertEqual(old is None,new is None)
            if new:
                self.assertTrue(new*new <= n and n%new == 0)

    def test_real_local(self):
        for n,f,w,expected in fixtures():
            self.assertTrue(power_two_local(n,f,w))
            self.assertEqual(global_test(n,f)[0],expected)
            self.assertEqual(verify(n,f,w),expected is None)
            self.assertFalse(verify(n,f,1))

    def test_double_adversary(self):
        f = 1 << 18
        p = 3*f+1
        self.assertTrue(verify(p,f,125))
        self.assertEqual(global_test(p*p,f)[0],p)
        self.assertFalse(verify(p*p,f,pow(125,p,p*p)))

    def test_boundary_global_only(self):
        n,f = large()
        self.assertEqual(n.bit_length(),131072)
        fast = global_test(n,f)
        self.assertEqual(fast,(None,2,[(5,0,0),(7,0,0),(4,0,0)]))
        full = global_test(n,f,2)
        self.assertEqual(full[0],None)
        self.assertEqual([t for _,_,t in full[2]], [16,14,13])


if __name__ == "__main__":
    unittest.main()
