import unittest
from math import gcd
from tools.transfer_race import prepare
from tools.resolvent_race import choices,scaled,passes
from tools.scalar_race import probe,trace_power


class TransferTests(unittest.TestCase):
    def test_host_control(self):
        seed = prepare(1019,20,19,187)
        self.assertEqual(seed.request(20,1,19),187)
        self.assertEqual(seed.checked(20,1,27),964)
        self.assertEqual(seed.all_checked(20,27),[160,281,496,964])
        self.assertEqual(seed.all_checked(10,27),[639,794])
        self.assertEqual(seed.all_checked(5,27),[666,821])

    def test_source_original(self):
        for p,h in ((317,7),(1019,20),(1019,12),(53,13),(97,16)):
            for c in choices(p,h,19):
                x = prepare(p,h,19,c)
                self.assertEqual(x.checked(h,1,19),c)

    def test_compared_to_all(self):
        for p,h in ((53,12),(101,15),(317,7),(1019,12),(1019,20)):
            for c in choices(p,h,19):
                src = prepare(p,h,19,c)
                for v in range(2,h+1):
                    if h%v:
                        continue
                    for t in (0,1,3,19,27,scaled(p,16384,2,3)):
                        self.assertEqual(src.all_checked(v,t),choices(p,v,t))

    def test_trace_dot(self):
        n,h = 1019,20
        src = prepare(n,h,19,187)
        for v in (2,4,5,10,20):
            g = probe(n,v,31)
            for a in range(1,v):
                if gcd(a,v)>1:
                    continue
                step = a*(h//v)
                check = sum(x*y*trace_power(h,(i+j*step)%h)
                            for i,x in enumerate(src.weights) for j,y in enumerate(g))
                self.assertEqual(src.request(v,a,31),check%n)

    def test_bad_points(self):
        src = prepare(1019,20,19,187)
        self.assertEqual(src.request(20,1,0),1)
        self.assertIsNone(src.checked(20,1,0))
        self.assertEqual(src.all_checked(20,0),[])
        for h,a in ((1,1),(6,1),(4,2),(5,0)):
            with self.assertRaises(ValueError):
                src.request(h,a,31)
        for n,h,t,c in ((1019,20,0,1),(1019,20,19,188),(1019,20,19,1054),(7,12,19,1)):
            with self.assertRaises(ValueError):
                prepare(n,h,t,c)

    def test_composite_derivations_are_rechecked(self):
        src = prepare(899,15,19,212)
        for t in range(1,15):
            for y in src.all_checked(15,t):
                self.assertTrue(passes(899,15,t,y))


if __name__ == "__main__":
    unittest.main()
