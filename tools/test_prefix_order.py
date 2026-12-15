from itertools import product
import unittest

from tools.prefix_order import orders, prefix
from tools.short_order import small_prime


def factors(n):
    out = []
    for d in range(2, n+1):
        while n % d == 0:
            out.append(d)
            n //= d
    return out


class TestPrefix(unittest.TestCase):
    def test_hostile(self):
        lists = list(product((0,1,2,3,4,5,6,7), repeat=2))
        for n in range(2,121):
            if small_prime(n):
                continue
            for a in range(1,n):
                for seq in [*lists,factors(n-1)]:
                    r = prefix(n,a,seq)
                    self.assertFalse(r.yes,(n,a,seq))
                    self.assertLessEqual(len(r.powers),len(seq)+1)
                    self.assertLessEqual(len(r.certify),len(seq))

    def test_prime_order_and_all_splits(self):
        for p in range(3,320):
            if not small_prime(p):
                continue
            cut = 1 << ((p.bit_length()+1)//2)
            for u in (1,2,3,4,6):
                if (p-1) % u:
                    continue
                l = factors((p-1)//u)
                for a in range(1,p):
                    order, v = 1,a
                    while v != 1:
                        v = v*a % p
                        order += 1
                    for seq in (l,l[::-1]):
                        r = prefix(p,a,seq)
                        self.assertLessEqual(len(r.powers),len(l)+1)
                        if order > u*cut:
                            self.assertTrue(r.yes,(p,a,u,seq))
                        if r.yes:
                            self.assertGreaterEqual(order,cut)

    def test_stop_without_tail(self):
        def seq():
            yield 2
            yield 2
            yield 2
            yield 2
            raise AssertionError("unexpected request after f=16")
        r = prefix(97,5,seq())
        self.assertTrue(r.yes)
        self.assertEqual(r.powers,[48,48,48,48,96])
        self.assertEqual(r.certify,[2,2,2,2])

    def test_dropped_factor_and_cached_power(self):
        # v=1 on the first request. The final main power must be absent.
        r = prefix(97,25,[2,2,2,2,2,3])
        self.assertTrue(r.yes)
        self.assertEqual(r.powers,[48,24,24,24,24])
        self.assertNotIn(96,r.powers)
        self.assertEqual(r.certify,[2,2,2,2])
        # 4 is composite, so it must not be retained. Dropping it is safe.
        r = prefix(97,pow(5,4,97),[4,2,2,2,3])
        self.assertTrue(r.yes)
        self.assertNotIn(4,r.certify)
        self.assertFalse(prefix(97,5,[4,2,2,2,3]).yes)

    def test_boundary(self):
        s = orders(131072)
        self.assertEqual((s["random_bits"],s["max_unfactored_exponent"]),(49153,512))
        self.assertEqual(s["minimum_retained_bits"],65537)
        self.assertEqual(s["exponent_slack"],48)
        for b in range(131072,262145):
            self.assertGreater(orders(b)["exponent_slack"],0)
        for e in (20,32,64,127,1024):
            for b in ((1<<e)-1,1<<e,(1<<e)+1):
                self.assertGreater(orders(b)["exponent_slack"],0)

    def test_dyadic_fee(self):
        charges = [38,26,19,15,11,9,7,5,4,3,2,1,0]
        total = 0
        for j,c in enumerate(charges,1):
            if c:
                total += (c-charges[j])*(1<<j)
            for e in range(33):
                self.assertLessEqual((e+1)**13,1 << (c+j*e))
        self.assertEqual(total,8532)
        self.assertLess(20**13,2*19**13)
