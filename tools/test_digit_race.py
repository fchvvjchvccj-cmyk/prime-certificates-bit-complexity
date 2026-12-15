import unittest
from random import Random
from tools.digit_race import (close, gate, inputs, equations, build, inspect, verify, value)


class DigitTests(unittest.TestCase):
    def test_approximations(self):
        for f in range(1,78):
            for d in range(f):
                for a in (1,2,3,8,49,101):
                    s,t,c = close(f,d,a)
                    self.assertTrue(0 < s <= a and abs(t)*a < f)
                    self.assertEqual((s*d-t)%f,0)
                    self.assertLessEqual(c,2*a.bit_length())

    def test_endpoints(self):
        for y,idx in ((3,0),(640,1),(665,2)):
            f = 512
            n = (1+f)*(1+f*y)
            s,t,pts,_ = build(n,f)
            self.assertEqual(inspect(n,f,s,t,pts),f+1)
            poly,end = list(equations(n,f,s,t))[idx]
            self.assertGreaterEqual(end,1)
            self.assertEqual(value(poly,1),0)
            pts[idx] = tuple(x for x in pts[idx] if x != 1)
            with self.assertRaises(ValueError):
                inspect(n,f,s,t,pts)

    def test_hidden_divisors(self):
        rng = Random(739)
        count = 0
        for _ in range(450):
            f = rng.randrange(4096,300000)
            x = rng.randrange(1,12)
            y = rng.randrange(x,3*f)
            n = (f*x+1)*(f*y+1)
            try:
                inputs(n,f)
            except ValueError:
                continue
            s,t,pts,_ = build(n,f)
            p = inspect(n,f,s,t,pts)
            self.assertTrue(p and p*p <= n and n%p == 0)
            self.assertLessEqual(sum(map(len,pts)),21)
            count += 1
        self.assertGreater(count,100)

    def test_local_and_square(self):
        f = 1 << 18
        p = f*3+1
        self.assertTrue(verify(p,f,125,*build(p,f)[:3]))
        self.assertFalse(verify(p*p,f,pow(125,p,p*p),*build(p*p,f)[:3]))
        self.assertFalse(verify(p,f,1,*build(p,f)[:3]))

    def test_tamper(self):
        n,f = 786433,1 << 18
        s,t,pts,_ = build(n,f)
        self.assertFalse(verify(n,f,125,s,t+1,pts))
        self.assertFalse(verify(n,f,125,0,t,pts))
        self.assertFalse(verify(n,f,125,s,t,pts[:2]))
        with self.assertRaises(ValueError):
            inputs((1 << 80)+1,1 << 18)

    def test_uniform_gate(self):
        self.assertEqual(gate(131072),1 << 39325)
        for b in range(65,600):
            f = gate(b)
            n = (1 << b)-f+1
            _,e,m = inputs(n,f)
            self.assertTrue(2*e < f*m and 4*m**3 <= f)


if __name__ == "__main__":
    unittest.main()
