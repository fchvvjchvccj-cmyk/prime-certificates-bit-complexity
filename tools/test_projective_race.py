import random
import unittest
from .degree_race import demos,prime
from .projective_race import all_slots,bits,comparison,compress,digits,local,width


class ProjectiveTests(unittest.TestCase):
    def test_short(self):
        for n,h,F in demos():
            f,g = compress(n,F.left),compress(n,F.right)
            self.assertTrue(local(n,h,f,g))
            self.assertFalse(local(n,h,f[:-1]+(0,),g))
            self.assertFalse(local(n,h,f,g[:-1]+(0,)))
            self.assertTrue(local(n,h,tuple(-v for v in f),g))
            self.assertFalse(local(n,h,f[:-1]+(n,),g))

    def test_unequal_offsets(self):
        rng = random.Random(379)
        for h in (3,5,11,23):
            for a,b in ((1,4),(7,9),(10,3),(128,121)):
                f = [rng.randrange(1-(1<<a),1<<a) for _ in range(h)]
                g = [rng.randrange(1-(1<<b),1<<b) for _ in range(h)]
                x,y = digits(f,h,a),digits(g,h,b)
                c = all_slots(x,y,width(h,a,b))
                r = [sum(f[i]*g[(j-i)%h] for i in range(h)) for j in range(h)]
                self.assertEqual(len({u-v for u,v in zip(c,r)}),1)
                for n in (9,51,67):
                    self.assertEqual(len({v%n for v in r}),len({u%n for u in c}))

    def test_volume(self):
        rng = random.Random(379)
        for n in range(2,100):
            if not prime(n):
                continue
            for k in range(1,16):
                p = tuple(rng.randrange(n) for _ in range(k))+(1,)
                f = compress(n,p)
                self.assertIsNotNone(f)
                b = bits(n.bit_length(),k)
                self.assertEqual(b,(n.bit_length()*k+k)//(k+1))
                self.assertLess(max(map(abs,f)),1<<b)
                self.assertTrue(all((v-f[-1]*q)%n==0 for v,q in zip(f,p)))

    def test_forged(self):
        # Both factors vanish after reduction at a prime divisor of 9.
        self.assertFalse(local(9,5,(3,3),(3,3,3,3)))
        with self.assertRaises(ValueError):
            all_slots((1,1,1),(1,1,1),2)
        with self.assertRaises(ValueError):
            digits((8,-2),2,3)

    def test_cost(self):
        self.assertEqual(comparison(13,1),(5,7,109227,114688,14,6620061460,9733279360))
        self.assertEqual(comparison(17,1,minimum=True)[5],8302701276)
        self.assertEqual(comparison(17,1)[5],12935367672)
        self.assertEqual(comparison(19,1,minimum=True)[5],10355372412)


if __name__ == "__main__":
    unittest.main()
