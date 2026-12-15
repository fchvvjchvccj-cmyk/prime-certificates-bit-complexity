import unittest

from tools.signed_rate import light_products, order, room, start, supported


class SignedRateTest(unittest.TestCase):
    def test_explicit(self):
        for bits,j in ((2048,64),(4096,409),(131072,32768)):
            row = supported(bits)
            self.assertEqual(row["cofactor_exponent"],j)
            k,fee = row["divisor_power"],row["fee"]
            m = row["arithmetic_maximum_j"]
            self.assertGreater(room(bits,m,k,fee),0)
            self.assertLessEqual(room(bits,m+1,k,fee),0)
        for b in range(2048,262145):
            self.assertGreater(supported(b)["exponent_slack"],0)
        for i in (19,24,32,55,512,1024):
            for b in ((1<<i)-1,1<<i,(1<<i)+1):
                self.assertGreater(supported(b)["exponent_slack"],0)

    def test_near_full(self):
        for r in (2,3,4,5,7,8,13,20,64,100,1000):
            k = 6*r
            fee = k*k*(1 << k)
            b = start(r)
            for bits in (b,b+1,b+r,2*b-1,2*b,1<<b.bit_length()):
                j = bits//2 - bits//r
                self.assertEqual((bits+1)//2+j,bits-bits//r)
                self.assertGreater(room(bits,j,k,fee),0)

    def test_lifted_triples(self):
        for p in (17,29,41,97,127,257,521):
            h = min(p-1,40)
            for scale in (1,2,p-1,pow(1<<12,-1,p)):
                for b in (2,4,8):
                    self.assertGreater(light_products(p,h,scale,b,p-1),0)

    def test_uniform_across_admissible_splits(self):
        # For one fixed scale per input, every split satisfying the
        # numerical upper bound works for every high-order word.
        hits = 0
        for p in (97,127,193,257,337,641,769):
            for s in (1,3,p-1):
                for x in range(1,min(p,60)):
                    d = order(x*s,p)
                    for t in range(1,10):
                        if (p-1)%t == 0 and t*(1<<((p.bit_length()+1)//2)) < d:
                            g = pow(x*s,t,p)
                            self.assertGreater(order(g,p)**2,p)
                            hits += 1
        self.assertGreater(hits,100)
