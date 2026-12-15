import unittest
from itertools import product

from tools.prefix_order import prefix
from tools.reuse_order import reuse
from tools.short_order import small_prime


class ReuseTest(unittest.TestCase):
    def check(self,n,a,l):
        old,new = prefix(n,a,l), reuse(n,a,l)
        if old.yes:
            self.assertTrue(new.yes,(n,a,l))
        if new.yes:
            self.assertTrue(small_prime(n),(n,a,l))
        self.assertNotIn(2,new.certify)
        self.assertEqual(len(set(new.certify)),len(new.certify))
        self.assertLessEqual(len(new.powers),len(l)+1)
        return new

    def test_adversarial(self):
        trials = 0
        for n in range(2,98):
            for a in range(1,n):
                for l in product((0,1,2,3,4,5,6),repeat=2):
                    self.check(n,a,l)
                    trials += 1
        self.assertEqual(trials,228144)

    def test_prime_factorizations(self):
        for n in range(3,400):
            l,rem = [],n-1
            for q in range(2,n):
                while rem%q == 0:
                    rem //= q
                    l.append(q)
            for a in range(1,n):
                for seq in (l,l[::-1]):
                    new = self.check(n,a,seq)
                    self.assertEqual(new.yes,prefix(n,a,seq).yes)

    def test_dyadic(self):
        for n,x,k in ((17,3,3),(97,5,4),(257,3,5),(65537,3,9)):
            def no_auth(q):
                raise AssertionError(("unexpected factor check",q))
            def no_tail():
                yield from [2]*k
                raise AssertionError("tail was read")
            r = reuse(n,x,no_tail(),no_auth)
            self.assertTrue(r.yes)
            self.assertEqual(r.powers,[(x,(n-1)//2)])
            self.assertEqual(r.products,1)
            self.assertEqual(r.reused,[2]*(k-1))

    def test_other_primes(self):
        r = self.check(163,2,[3,3,3,3,2])
        self.assertTrue(r.yes)
        self.assertEqual(r.powers,[(2,54),(pow(2,54,163),3)])
        self.assertEqual(r.certify,[3])

    def test_nonunits_and_reordering(self):
        self.assertEqual(reuse(561,5,[2]*4+[5,7]).reason,"sign")
        self.assertFalse(reuse(35,5,[2,17]).yes)
        self.assertTrue(self.check(97,25,[2]*5+[3]).yes)
        self.assertTrue(self.check(97,5,[2,2,4,2,3]).yes)
