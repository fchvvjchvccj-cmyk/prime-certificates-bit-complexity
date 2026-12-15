import unittest
from dataclasses import replace
from random import Random

from tools.half_race import demos
from tools.packed_race import make,inspect,pack,folded,width,product_steps,Input
from tools.shift_race import Packet,local,perm


class PackedTests(unittest.TestCase):
    def test_words(self):
        for n,plan,w in demos():
            p = make(plan,w)
            self.assertTrue(inspect(n,p))
            self.assertEqual(tuple((v-p.u)%n for v in p.x),plan.packet(n,w).coeffs)
            self.assertFalse(inspect(n,replace(p,x=(p.x[0]+1,)+p.x[1:])))
            self.assertFalse(inspect(n,replace(p,w=1)))
            self.assertFalse(inspect(n,replace(p,x=(p.u,)*len(p.x))))

    def test_late(self):
        x = (27,1,3,1,1,3,3,3,3,1,1,3,1)
        # Replace the constant by its signed lift, preserving the residues.
        f = (-sum(x[1:]),)+x[1:]
        p = Input(32,24,(8,4),tuple(z+32 for z in f))
        self.assertFalse(inspect(51,p))
        self.assertFalse(inspect(51,replace(p,shifts=(8,))))
        for a,valid in ((8,True),(4,False)):
            out = folded(p.x,perm(13,a,p.x),p.w)
            self.assertEqual(all(v%51==13*32**2%51 for v in out),valid)

    def test_every_column(self):
        rnd = Random(13)
        for n in (4,9,15,41,51,103,331,2**65+1):
            for h in range(2,16):
                u = h*75
                w = width(h,7)
                for _ in range(3):
                    f = [rnd.randrange(-75,76) for _ in range(h-1)]
                    f.insert(0,-sum(f))
                    g = list(reversed(f))
                    x,y = [v+u for v in f],[v+u for v in g]
                    out = folded(x,y,w)
                    for i in range(h):
                        expected = sum(f[j]*g[(i-j)%h] for j in range(h))
                        self.assertEqual(out[i]-h*u*u,expected)
                    # Compare complete local decisions on malformed data too.
                    A = (h-1,)
                    self.assertEqual(inspect(n,Input(u,w,A,x)),local(n,Packet(h,A,tuple(t%n for t in f))))

    def test_ambiguity(self):
        # 3 * 1^2 = 2^2 - 1. All-maximal slots alias zero.
        self.assertEqual(pack((1,1,1),2)**2%(2**6-1),0)
        with self.assertRaises(ValueError):
            folded((1,1,1),(1,1,1),2)
        self.assertEqual(folded((1,1,1),(1,1,1),3),(3,3,3))
        with self.assertRaises(ValueError):
            pack((-1,),3)

    def test_clock(self):
        self.assertEqual(product_steps(16384,13,131087),(209,11451062349))
        self.assertEqual(product_steps(16384,11,131087),(177,8212960717))
        self.assertEqual(158328378+11451062349-11453802336,155588391)
        for k in (1,5,8192,16384,32768):
            for h in (2,3,5,7,11,13,17,65537):
                for b in (1,8,500,131072,10**8):
                    w = width(h,(b+1)//2)
                    j,cost = product_steps(k,h,w)
                    self.assertLess(k*(j-1),2*h*w)
                    self.assertGreaterEqual(k*j,2*h*w)
                    if cost <= b*b+b:
                        self.assertLess(32*h*h,k)


if __name__ == "__main__":
    unittest.main()
