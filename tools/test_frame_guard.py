import unittest
from random import Random

from tools.frame_guard import charges, emulate, whole


class FrameTest(unittest.TestCase):
    def verify(self,n,x,k):
        c = charges(n.bit_length(),x.bit_length(),k)
        self.assertEqual(emulate(n,x,k),(n,x,x,c["loading"]))

    def test_exhaustive(self):
        for n in range(32):
            for x in range(n+1):
                for k in (1,2,3,5,8):
                    self.verify(n,x,k)

    def test_exact_and_partial_blocks(self):
        rnd = Random(421)
        for k in (1,2,3,4,7,8,16,32):
            for b in (2*k-1,2*k,2*k+1,3*k,4*k+2):
                n = (1<<b)-1
                for j in (0,1,k-1,k,k+1,b-1,b):
                    if j <= b:
                        x = (1<<(j-1)) | rnd.getrandbits(j-1) if j else 0
                        self.verify(n,x,k)

    def test_fees(self):
        row = whole(131072)
        self.assertEqual(row["loading"],14713206)
        self.assertEqual(row["through_guard"],165531811)
        for k in (16384,16385,20001,65536):
            for m in (8,9,15,32,128,65535):
                for d in (-2,-1,0,1,2):
                    b = max(m*k+d,8*k)
                    fees = whole(b,k)
                    self.assertLessEqual(64*fees["through_guard"],b*b)
                    self.assertGreaterEqual(fees["limbs"]*k,b+2)

    def test_invalid(self):
        for args in ((2,3,1),(3,-1,3),(4,1,0)):
            with self.assertRaises(ValueError):
                emulate(*args)
