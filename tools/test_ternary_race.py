import unittest

from .ternary_race import scan,changing,scan_lengths,triplet,columns,label,rounds,RAD


def power3(h):
    while h and h%3 == 0:
        h //= 3
    return h == 1


class TernaryTests(unittest.TestCase):
    def test_all_small(self):
        for n in range(3,1<<14,2):
            bits = [i for i in range(n.bit_length()) if n>>i&1]
            expected = (len(bits)==3 and bits[2]==2*bits[1] and not power3(bits[1]))
            out = scan(n)
            self.assertEqual(columns(n),out)
            self.assertEqual(out.reject,expected)
            self.assertEqual(out.scans>0,len(bits)==3)
            self.assertLessEqual(out.scans,rounds(n.bit_length()))
            if out.reject:
                self.assertTrue(any(n%i==0 for i in range(2,n)))

    def test_equal_and_almost_equal(self):
        for a in range(1,10**5,37):
            self.assertEqual(scan_lengths(a-1,a-1)[0],not power3(a))
        for i in range(1,25):
            for d in (-1,0,1):
                g = RAD**i+d
                self.assertEqual(scan_lengths(g-1,g-1)[0],not power3(g))
                self.assertFalse(scan_lengths(g-1,g-1+RAD**i)[0])

    def test_dangerous_low_digits(self):
        # A bad low digit cannot prove the entire gaps coincide.
        x,y = 732,732+RAD
        n = (1<<(x+y))+(1<<x)+1
        actual = columns(n)
        self.assertEqual(actual.scans,2)
        self.assertFalse(actual.reject)
        self.assertEqual(actual,scan(n))
        with self.assertRaises(ValueError):
            _ = actual.reject_fuel

    def test_unbounded_families(self):
        for k in range(35):
            a = 19*3**(k+2)
            self.assertTrue(scan_lengths(a-1,a-1)[0])
        for k in range(1,10):
            b = changing(k)
            self.assertTrue(scan_lengths(b-1,b-1)[0])
        for h in (19*3**8,changing(1),3**11,65536):
            n = triplet(h)
            self.assertEqual(scan(n),columns(n))
        self.assertEqual(scan(triplet(65536)).reject_fuel,4456466)
        self.assertEqual(triplet(changing(0)),73)
        self.assertFalse(scan(73).reject)

    def test_no_rescan(self):
        self.assertEqual(scan((1<<131071)+1).miss_overhead,2*131072+1)
        for i in (1,2,6,12):
            self.assertFalse(scan_lengths(3**i-1,3**i-1)[0])

    def test_budget(self):
        self.assertEqual(rounds(131072),2)
        self.assertEqual(label(131072,2)+3,4456432)
        for r in range(17,192):
            for b in (1<<r,(1<<r)+1,(1<<(r+1))-1):
                self.assertLessEqual(2048*(label(b,rounds(b))+3),b*b)
        with self.assertRaises(ValueError):
            scan(2)


if __name__ == "__main__":
    unittest.main()
