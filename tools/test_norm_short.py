import unittest
from itertools import product
from tools.class_race import value
from tools.norm_race import check, coefficients, cyclo
from tools.norm_short import sparse, layout, recover, initial, possible_size


class ShortRelations(unittest.TestCase):
    def test_two_targets(self):
        f = initial(53,13,15)
        self.assertEqual(f,initial(53,13,46))
        self.assertEqual(sum(value(cyclo(13),x)%53 == 0 and value(f,x)%53 == 0
                             for x in range(53)),2)
        self.assertFalse(check(53,13,f))
        for z,y in ((15,46),(46,15)):
            w,_ = recover(53,13,z,f)
            self.assertTrue(check(53,13,w))
            self.assertEqual(value(w,z)%53,0)
            self.assertNotEqual(value(w,y)%53,0)
            self.assertLessEqual(max(map(abs,w)),2)

    def test_nonzero_multiplier(self):
        w,i = recover(13,12,2,(-1,5,1))
        self.assertEqual(i,1)
        self.assertTrue(check(13,12,w))
        self.assertEqual(value(w,2)%13,0)

    def test_many_orders(self):
        for p in (5,7,13,17,29,31,61,97):
            for h in range(2,min(p,15)):
                if (p-1)%h:
                    continue
                r = next(t for t in range(1,p) if value(cyclo(h),t)%p == 0)
                f = initial(p,h,r)
                w,i = recover(p,h,r,f)
                row = layout(p.bit_length(),h)
                self.assertLessEqual(len(w)-1,2*h)
                self.assertLess(i,row["degree"])
                self.assertLessEqual(max(map(abs,w)).bit_length(),row["magnitude_bits"])
                self.assertTrue(check(p,h,w))

    def test_screen(self):
        for h in range(1,151):
            g = sparse(h)
            self.assertLessEqual(sum(g),h)
            self.assertTrue(all(a >= 0 for a in g))

    def test_width(self):
        for b in (65,2048,131072):
            for h in (1,2,3,7,12,29,32,105,128,256,1024):
                row = layout(b,h)
                self.assertLessEqual(row["magnitude_bits"],row["width_bound"])
                self.assertGreaterEqual(row["block"]*row["degree"],b)

    def test_reject(self):
        for h in range(1,10):
            d = len(cyclo(h))-1
            for w in product((-1,0,1),repeat=min(d,4)):
                det,_ = coefficients(h,w)
                self.assertLessEqual(abs(det),sum(map(abs,w))**d)
                for n in (7,27,97,1009):
                    if not possible_size(n,h,w):
                        self.assertFalse(check(n,h,w))
        self.assertFalse(possible_size(65537,5,(1,-1,1,1)))
        self.assertTrue(possible_size(65537,32,(-2,1)))
        self.assertTrue(possible_size(3,1,(0,)))


if __name__ == "__main__":
    unittest.main()
