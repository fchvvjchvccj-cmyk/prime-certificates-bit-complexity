import random
import unittest

from .wide_slot import compare,bill,total
from .degree_race import demos
from .projective_race import all_slots,compress,digits,bits,width


class WideSlotTests(unittest.TestCase):
    def one(self,k,N,L,n,x,y):
        r = compare(k,N,L,n,x,y)
        self.assertEqual(r.equal,x%n==y%n)
        self.assertEqual((r.second,r.modulus,r.mark,r.rounds),(y,n,0,L))
        self.assertEqual(r.steps,bill(k,N,L))
        self.assertTrue(y<r.first+n and r.first<y+2*n)
        self.assertLess(r.first,1<<(k*N))
        if r.equal:
            self.assertIn(r.first,(y,y+n))

    def test_all_small(self):
        for k,N in ((1,1),(1,2),(1,3),(2,2)):
            D = 1<<(k*N)
            for n in range(1,D,2):
                for y in range(D-n+1):
                    for x in range(D):
                        for L in range(1,N+1):
                            if abs(x-y)<n*(1<<(k*L)):
                                self.one(k,N,L,n,x,y)

    def test_signed_limits(self):
        for k in (2,8,17,64):
            n = 2**(2*k)-1
            for L in (1,2,3):
                r = (1<<(k*L))*n
                for x in (0,n,r-1,r-n,r//2,r//2+1):
                    self.one(k,6,L,n,0,x)
                    self.one(k,6,L,n,x,0)
                with self.assertRaises(ValueError):
                    compare(k,6,L,n,r,0)

    def test_random_wide(self):
        rng = random.Random(142)
        for k,cols in ((4,13),(17,17),(32,23),(63,12)):
            D = 1<<(k*cols)
            for i in range(30):
                x,y = rng.randrange(D//2),rng.randrange(D//2)
                n = rng.randrange(3,D//2,2)
                self.one(k,cols,cols,n,x,y)
                self.one(k,cols,cols,n,y+n,y)

    def test_projective(self):
        for n,h,F in demos():
            f,g = compress(n,F.left),compress(n,F.right)
            a,b = (bits(n.bit_length(),len(z)-1) for z in (f,g))
            w = width(h,a,b)
            k,N = 2,(w+1)//2
            c = all_slots(digits(f,h,a),digits(g,h,b),w)
            for v in c:
                self.one(k,N,N-n.bit_length()//k,n,v,c[0])
                self.assertTrue(compare(k,N,N-n.bit_length()//k,n,v,c[0]).equal)

    def test_bounds(self):
        for args in [(1,1,1,2,0,1),(2,2,0,3,12,1),(3,2,1,5,1,62),(3,2,1,7,65,3)]:
            with self.assertRaises(ValueError):
                compare(*args)
        self.assertEqual(total(13,1,minimum=True)["total"],5018427660)
        self.assertEqual(total(19,1,minimum=True)["total"],10567718052)


if __name__ == "__main__":
    unittest.main()
