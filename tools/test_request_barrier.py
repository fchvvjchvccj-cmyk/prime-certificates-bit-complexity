import unittest
from fractions import Fraction
from itertools import product

from tools.bit_race_costs import costs
from tools.reuse_order import reuse


class RequestBarrierTests(unittest.TestCase):
    def test_negative_half_power(self):
        for n,a,k in ((17,3,3),(97,5,4),(257,3,5),(65537,3,9)):
            log = reuse(n,a,[2]*k,auth=lambda _: False)
            self.assertTrue(log.yes)
            self.assertEqual(log.powers,[(a,(n-1)//2)])
            self.assertTrue(all(pow(x,e,n) != 1 for x,e in log.powers))
            self.assertEqual(pow(a,log.powers[0][1],n),n-1)

    def test_every_accept_has_a_large_exponent(self):
        accepted = 0
        requests = list(product((1,2,3,4,5,6,7,11),repeat=2))
        for n in range(5,128):
            for a in range(1,n):
                for factors in requests:
                    log = reuse(n,a,factors)
                    if log.yes:
                        accepted += 1
                        d = max(e for _,e in log.powers)
                        self.assertGreaterEqual(d*d,n-1)
                        m = (d-1).bit_length()
                        self.assertLessEqual(n.bit_length(),2*m+2)
        self.assertGreater(accepted,0)

    def test_bound_lifted_base(self):
        # The second exponent belongs to the intermediate residue,
        # not the original word. The size argument must still count it.
        log = reuse(47,5,[23,2])
        self.assertTrue(log.yes)
        self.assertEqual(log.powers,[(5,2),(25,23)])
        self.assertGreaterEqual(log.powers[1][1]**2,46)
        self.assertLess(log.powers[0][1]**2,46)

    def test_mass_room(self):
        for b in [*range(65,8193),131072,2**32+1,2**200]:
            u,v,_ = costs(b)
            threshold = b*(b-2)
            self.assertLess(u+b,threshold)
            self.assertLess(v+b,threshold)
            # Integer form of the precondition used in expensive_mass.
            self.assertLess(3*b*u,(2*b+30)*threshold)
        b = 131072
        self.assertGreater(Fraction(b-33,3*b),Fraction(333,1000))
