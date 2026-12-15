import unittest
from random import Random

from tools.centred_race import (cases, demo, digits, large, search, transform,
                                verify, threshold)
from tools.class_race import value
from tools.orbit_race import Join, combined, find


class CentredTests(unittest.TestCase):
    def test_both_signs(self):
        for n,y in ((4021,None),(3659,None),(10919,61),(10679,59),(3721,61)):
            plan = demo(n)
            f,_ = combined(n,plan)
            self.assertEqual(f,60)
            self.assertLessEqual(f*f,n)
            self.assertEqual(search(n,f)[0],y)
            self.assertEqual(verify(n,plan),y is None)

    def test_signed_quotients(self):
        for f,x,y,last in ((4096,1,3276,(1,1)),(4096,-1,-4095,(2,-1)),
                           (4096,-1,4095,(1,-1)),(65024,1,-65025,(2,1))):
            n = abs((1+f*x)*(1+f*y))
            u,trace = search(n,f)
            self.assertTrue(u and u*u <= n and n%u == 0)
            self.assertEqual(trace["tests"][-1][:2],last)

    def test_linear_change(self):
        rng = Random(607)
        for _ in range(300):
            a = [rng.randint(-50,50) for _ in range(rng.randrange(3,5))]
            f = rng.randrange(8,100)
            for u in (1,-1):
                x = u*rng.randrange(1,50)
                y = abs(1+f*x)-1
                self.assertEqual(value(transform(a,f,u),y),f**3*value(a,x))

    def test_many_products(self):
        rng = Random(605)
        for _ in range(300):
            f = rng.randrange(1 << 22,1 << 26)
            x = rng.choice((1,-1))*rng.randrange(1,8)
            y = rng.choice((1,-1))*rng.randrange(10,2*f)
            n = abs((1+f*x)*(1+f*y))
            factor,_ = search(n,f)
            self.assertTrue(factor and n%factor == 0 and factor*factor <= n)

    def test_bad_shape(self):
        for n,f in ((123,7),(0,10),(193,64+1),(8**8+1,8)):
            with self.assertRaises(ValueError):
                digits(n,f)
        self.assertFalse(verify(899,Join(find(899,15),find(899,4))))

    def test_gate(self):
        for b in range(65,301):
            for sign in (1,-1):
                n,f = large(sign,b)
                self.assertEqual(f,threshold(b))
                self.assertEqual(n.bit_length(),b)
                self.assertEqual(digits(n,f)[0],sign)

    def test_boundary(self):
        self.assertEqual(threshold(131072),1 << 39326)
        for sign in (1,-1):
            n,f = large(sign)
            self.assertEqual(n.bit_length(),131072)
            _,info = cases(n,f)
            self.assertEqual(info["sign"],sign)
            divisor,data = search(n,f)
            self.assertIsNone(divisor)
            self.assertEqual(len(data["tests"]),6)


if __name__ == "__main__":
    unittest.main()
