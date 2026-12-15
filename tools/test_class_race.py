import unittest
from math import comb
from random import Random
from tools.class_race import (layout, delta, value, fence, checked_gaps,
                              ticket, inspect, power_two_local, verify)


def shifted(k):
    return tuple(comb(k,i)*(-3)**(k-i) for i in range(k+1))+(0,)*(16-k)


def sheet(c):
    return [(c, fence(c,1 << j,1 << (j+1))) for j in range(14)]


class ClassTests(unittest.TestCase):
    f = 1 << 18
    p = 3*f+1

    def test_counts(self):
        w = layout(131072)
        self.assertEqual((w["root_limit"],w["sample_limit"]), (224,1932))
        self.assertEqual((w["f_exponent"],w["with_f_and_r"]), (36864,96229610))
        for b in range(131072,131500):
            self.assertLessEqual(layout(b)["with_f_and_r"],735*b)

    def test_forward_difference(self):
        rng = Random(14224)
        for k in range(1,18):
            c = [rng.randrange(-30,31) for _ in range(k)]
            self.assertEqual(value(delta(c),23),value(c,24)-value(c,23))

    def test_all_roots_sampled(self):
        rng = Random(12345)
        for _ in range(50):
            c = [1]
            roots = rng.choices(range(1,100),k=rng.randrange(1,17))
            for r in roots:
                c = [a-r*b for a,b in zip([0]+c,c+[0])]
            samples = fence(c,1,101)
            self.assertTrue(set(roots).issubset(samples))
            self.assertTrue(checked_gaps(c,1,101,samples))
            for x in set(roots)-{1}:
                self.assertFalse(checked_gaps(c,1,101,tuple(t for t in samples if t != x)))

    def test_prime_arithmetic(self):
        c = shifted(8)
        self.assertTrue(verify(self.p,self.f,125,sheet(c)))
        self.assertFalse(verify(self.p,self.f,1,sheet(c)))
        self.assertFalse(verify(self.p,self.f,125,sheet(c)[:-1]))

    def test_adversarial_square(self):
        n = self.p*self.p
        w = pow(125,self.p,n)
        c = shifted(16)
        rows = sheet(c)
        self.assertTrue(power_two_local(n,self.f,w))
        self.assertTrue(all(ticket(n,self.f,1,j,c) for j in range(14)))
        self.assertEqual(inspect(n,self.f,1,1,*rows[1]),self.p)
        self.assertFalse(verify(n,self.f,w,rows))
        with self.assertRaises(ValueError):
            inspect(n,self.f,1,1,c,(2,4))

    def test_spoofed_gaps(self):
        # Two consecutive internal roots. Values at 1 and 10 alone would agree.
        self.assertFalse(checked_gaps((12,-7,1),1,10,(1,10)))
        self.assertFalse(checked_gaps((9,-6,1),2,4,(2,4)))
        self.assertFalse(checked_gaps((1,),1,5,(1,2,2,5)))
        self.assertFalse(checked_gaps((1,),1,5,(1,5,4,5)))
        self.assertFalse(checked_gaps((0,),1,5,(1,5)))

    def test_ticket_tampering(self):
        c = list(shifted(8))
        self.assertTrue(ticket(self.p,self.f,1,0,c))
        c[0] += 1
        self.assertFalse(ticket(self.p,self.f,1,0,c))
        self.assertFalse(ticket(self.p,self.f,1,0,[0]*17))
        self.assertFalse(ticket(self.p,self.f,1,0,[self.p**8]+[0]*16))
        self.assertFalse(ticket(self.p,self.f//2,1,0,shifted(8)))


if __name__ == "__main__":
    unittest.main()
