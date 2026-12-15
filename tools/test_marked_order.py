import unittest
from math import gcd

from tools.marked_order import compare, ladder, marked, profile
from tools.short_order import small_prime


class MarkedTest(unittest.TestCase):
    def test_complete_words(self):
        for d in range(14):
            raw = [marked(w,d) for w in range(1 << d)]
            self.assertEqual(len(set(raw)),1 << d)
            for x in raw:
                self.assertEqual(x.bit_length(),d+4)
                self.assertEqual(x % 8,3)
                self.assertNotEqual(x & (x-1),0)
        for b in (2048,2049,4096,131072,131087):
            d = 1+3*b//8
            self.assertGreater(marked(0,d)**3,1 << b)
            self.assertLess(marked((1 << d)-1,d)**2,1 << (b-1))

    def test_scale_order_classes(self):
        # The same scale must be used on all words of a given prime.
        for p in (263,521,1031,4099,8209):
            self.assertTrue(small_prime(p))
            for s in (1,2,3,p-1,pow(1<<20,-1,p)):
                groups = {}
                x = 11
                while x*x < p:
                    a = s*x % p
                    order, v = 1,a
                    while v != 1:
                        order += 1
                        v = v*a % p
                    groups.setdefault(order,[]).append(x)
                    x += 8
                for order, group in groups.items():
                    products = {x*y for x in group for y in group}
                    self.assertLessEqual(len(products),order)
                    for t in products:
                        self.assertEqual(pow(t*s*s,order,p),1)

    def test_last_operand_bound(self):
        matches,extra = set(),0
        for n in range(3,384,2):
            for u in (0,1):
                r = 1 << ((4*n-1).bit_length()+u)
                for x in range(1,n):
                    rec = compare(n,x,r)
                    t = rec["result"]
                    # The last operation multiplies by x itself. The stronger
                    # running < x+n bound eliminates the second representation.
                    self.assertLess(t,x+n)
                    self.assertEqual(rec["guard_reject"], t == x)
                    if rec["guard_reject"]:
                        matches.add((t-x)//n)
                    if gcd(x,n) == 1:
                        self.assertEqual(rec["guard_reject"],rec["order_divides_12"])
                    elif rec["guard_reject"] and not rec["order_divides_12"]:
                        extra += 1
        self.assertEqual(matches,{0})
        self.assertGreater(extra,0)

    def test_clock(self):
        for k in (16384,16385,32768,65536):
            for m in (8,9,10,31,100,1024):
                for offset in (-2,-1,0,1,2):
                    b = max(8*k,m*k+offset)
                    row = profile(b,k)
                    self.assertLessEqual(64*row["loaded_power_clock"], b*b)
                    self.assertLessEqual(64*row["unrolled_guard_clock"], b*b)
                    self.assertEqual(row["unrolled_guard_clock"],
                                     row["loaded_power_clock"]-11+row["roundtrip"])
                    self.assertEqual(row["limbs"],(b+2+k-1)//k)
        self.assertEqual(profile(131072)["limbs"],9)

    def test_compare_restore_sweep(self):
        # A column contains the four operands, one marker, and raw x.
        # The comparator restores the initial sheet regardless of the exit.
        for k in (1,2,3,4,7):
            mask = (1 << k)-1
            for n in range(3,129,2):
                blocks = ((4*n-1).bit_length()+k-1)//k
                r = 1 << (blocks*k)
                for x in range(1,n):
                    t = ladder(n,x,r)
                    same,rows = True,[]
                    for i in range(blocks):
                        v = (x >> (i*k)) & mask
                        z = (t >> (i*k)) & mask
                        m = (n >> (i*k)) & mask
                        same = same and z == v
                        rows.append((0,0,m,v,False,v))
                    self.assertEqual(same,t == x)
                    def value(col):
                        return sum(row[col] << (i*k) for i,row in enumerate(rows))
                    self.assertEqual([value(col) for col in range(6)],[0,0,n,x,0,x])

    def test_invalid(self):
        for q in ((0,-1),(-1,1),(8,3)):
            with self.assertRaises(ValueError):
                marked(*q)
        for q in ((10,1,64),(5,5,32),(7,1,31),(7,3,16)):
            with self.assertRaises(ValueError):
                ladder(*q)
        with self.assertRaises(ValueError):
            profile(131071)
