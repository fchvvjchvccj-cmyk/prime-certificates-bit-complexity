import unittest
from math import gcd
from random import Random
from tools.fold_race import fold, school, passes, decode, encode, packed
from tools.norm_race import check, coefficients


class FoldTests(unittest.TestCase):
    def test_determinant(self):
        rng = Random(115)
        for h in (2,4,8,16,32):
            for _ in range(20):
                f = [rng.randrange(-12,13) for _ in range(rng.randrange(0,2*h+4))]
                self.assertEqual(fold(h,f),coefficients(h,f))
                self.assertEqual(fold(h,f),fold(h,f,school))

    def test_sign_carry(self):
        rng = Random(990)
        for d in (1,2,4,5,16,28,31):
            for bits in (1,2,7,8,9,15,16,17,23,31,65,111):
                m = (1 << bits)-1
                u = rng.choices([-m,0,m],k=2*d)
                v = rng.choices([-m,0,m],k=2*d)
                self.assertEqual(packed(u,v),school(u,v))
                self.assertEqual(packed([m]*len(u),[-m]*len(v)),school([m]*len(u),[-m]*len(v)))

    def test_zero_and_constant(self):
        for h in (2,4,8,16,32,128):
            d = h//2
            for c in (-2,0,3):
                self.assertEqual(fold(h,[c]),((-c)**d,d*(-c)**(d-1)))
            self.assertEqual(fold(h,[1]+[0]*(d-1)+[1]),fold(h,[]))

    def test_ternary_control(self):
        word = "0102200012201201000022120021221102102112020010112201221120022101"
        f = [int(c)-1 for c in word]
        self.assertTrue(passes(65537,128,f))
        self.assertEqual(fold(128,f),fold(128,f,school))
        self.assertTrue(passes(65537,32,[-2,1]))

    def test_local(self):
        for n in (3,5,15,17,97,257,1649):
            for h in (2,4,8,16):
                for f in ((0,),(1,1),(2,-3,1),(-1,0,0,1),(0,-1,-3,1,-4,-4,-4,4)):
                    self.assertEqual(passes(n,h,f),check(n,h,f))
                    if passes(n,h,f):
                        self.assertEqual((n-1)%h,0)
                        self.assertEqual(gcd(n,h),1)

    def test_payload_bound(self):
        rng = Random(12654)
        for k in range(11):
            d = 1 << k
            for _ in range(4):
                f = [rng.randrange(-40,41) for _ in range(2*d+1)]
                b = (sum(map(abs,f))+1).bit_length()
                trace = []
                fold(2*d,f,trace=trace)
                self.assertEqual(len(trace),k+1)
                for i,(length,width) in enumerate(trace):
                    self.assertEqual(length,1 << (k-i))
                    self.assertLessEqual(width,b << i)
                    self.assertLessEqual(2*length*(width+1),2*d*(b+1))

    def test_roundtrip(self):
        for width in (1,4,21):
            m = 1 << (8*width-1)
            row = [-m,-1,0,1,m-1]
            off = int.from_bytes((bytes(width-1)+bytes((128,)))*len(row),"little")
            mod = (1<<(8*width*len(row)))+1
            self.assertEqual(decode(encode(row,width,off),len(row),width,off,mod),row)

    def test_degenerate(self):
        for d in (0,1,3,6,12):
            with self.assertRaises(ValueError):
                fold(d,[1,2,3])


if __name__ == "__main__":
    unittest.main()
