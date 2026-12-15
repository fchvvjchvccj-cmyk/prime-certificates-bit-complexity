import unittest
from math import gcd

from tools.column_race import toy, check, column
from tools.offset_relations import determinant


class ColumnTests(unittest.TestCase):
    def test_both(self):
        for n, g, f, h in ((97, 5, 4, 9), (97, 5, 12, 9), (1009, 11, 6, 31)):
            labels, rows, c = toy(n, g, f, h)
            self.assertLess(len(rows), n-1)
            self.assertEqual(abs(determinant(rows)), n-1)
            args = n, f, h, 1, labels, rows, 1
            self.assertTrue(check(*args, pivot=len(rows)-1))
            self.assertTrue(check(*args, coords=c))
            col = column(rows, len(rows)-1)
            self.assertEqual(gcd(col[1], n-1), 1)
            self.assertEqual([a*pow(col[1], -1, n-1) % (n-1) for a in col], c)

    def test_local_projections(self):
        labels, rows, c = toy(97, 5, 12, 9)
        args = 97, 12, 9, 1, labels, rows, 1
        self.assertTrue(check(*args, coords=c))
        self.assertFalse(check(97, 5, *args[2:], coords=c))
        self.assertFalse(check(97, 2, *args[2:], coords=c))
        for i in range(1, len(c)):
            changed = c.copy()
            changed[i] = (c[i]+1) % 96
            self.assertFalse(check(*args, coords=changed))

    def test_corruption(self):
        x, rows, c = toy()
        self.assertFalse(check(97, 4, 9, 1, x, rows[:-1]+rows[:1], 1, coords=c))
        self.assertFalse(check(97, 4, 9, 1, x, rows, 1, coords=c, pivot=0))
        self.assertFalse(check(97, 4, 9, 1, x, rows, 2, coords=c))
        self.assertFalse(check(97, 4, 9, 1, [1]*len(x), rows, 1, coords=c))
        self.assertFalse(check(91, 6, 9, 1, x, rows, 1, coords=c))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            toy(91)
        with self.assertRaises(ValueError):
            column([], 0)


if __name__ == "__main__":
    unittest.main()
