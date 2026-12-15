import unittest
from tools.brief_race import prefix, guard_failures


class BriefTests(unittest.TestCase):
    def test_prefix(self):
        for c,length in enumerate((1,343,685,1027)):
            row = prefix(c=c)
            self.assertEqual((row["width"],row["H"]), (length,158328379+1368*c))
            self.assertEqual(row["saving"],7989867-1368*c)
            self.assertEqual((row["V"], row["U"]), (11453802336,11454064448))

    def test_floor(self):
        for k in (16384, 17171, 32768):
            for b in (8*k, 8*k+1, 9*k-2, 9*k-1, 11*k+1, 2**19, 2**21-1):
                for c in (0,1,3,16,32):
                    row = prefix(b,c,k)
                    self.assertGreater(row["slack"], 0)
                    if c <= 3:
                        self.assertLess(12*(row["width"]+4), b)

    def test_both_markers(self):
        p = (1 << 127)-1
        for bit,x in enumerate((19,27)):
            self.assertEqual(list(guard_failures(p,pow(x,-1,p),1)), [(bit,x)])

    def test_collisions(self):
        p = (1 << 127)-1
        for width in range(1,7):
            for r in range(width+1):
                tag = (1 << r)-1
                base = (1 << (width+3))+8*tag+3
                hits = list(guard_failures(p,pow(base,-1,p),width,r,tag))
                self.assertEqual(len(hits), 1 << r)
                self.assertEqual({x for _,x in hits}, {base})

    def test_range(self):
        for params in [(131071,), (131072,33), (131072,-1), (131072,0,16383)]:
            with self.assertRaises(ValueError):
                prefix(*params)
        with self.assertRaises(ValueError):
            list(guard_failures(127,1,1))


if __name__ == "__main__":
    unittest.main()
