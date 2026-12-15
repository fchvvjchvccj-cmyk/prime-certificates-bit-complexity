import unittest
from tools.shared_race import check, diagram, footprint, toy


class SharedTests(unittest.TestCase):
    def test_compatible(self):
        for n, g, f, h in ((97, 5, 4, 9), (97, 5, 6, 9), (97, 5, 96, 9),
                           (1009, 11, 6, 31), (1009, 11, 1008, 31)):
            places, xs, rows = toy(n, f, h, g)
            self.assertTrue(check(n, f, h, 1, places, xs))
            for a, b, c in rows:
                self.assertTrue(0 < a < b < c)
                self.assertEqual(a+b, c)
                self.assertEqual(xs[a]*xs[b] % n, xs[c])
            self.assertEqual(len(places), len(set(places.values())))

    def test_bad_coordinates(self):
        places, xs, _ = toy(97, 4, 9, 5)
        for i in places:
            self.assertFalse(check(97, 4, 9, 1, {**places, i: 0}, xs))
        self.assertFalse(check(97, 4, 9, 1, {2: places[2]}, xs))
        self.assertFalse(check(97, 5, 9, 1, places, xs))
        self.assertFalse(check(97, 2, 9, 1, places, xs))
        for t in (1, 2, 3, 4, 5, 48, 96):
            self.assertFalse(check(97, 4, 9, 1, places, {**xs, t: 0}))

    def test_window(self):
        for b in (131072, 131073, 262144, 2**20, 2**30):
            obj = footprint(b)
            self.assertGreater(obj["full_index_writes_lower"], b*b)
        self.assertEqual(footprint(131072)["rare_branch_max_bits_per_seed"], 204)
        with self.assertRaises(ValueError):
            footprint(131071)

    def test_closed(self):
        for n in range(23, 400):
            pool, rows = diagram(n, n-1, {2: 1, 3: n//3})
            self.assertTrue(all(a in pool and b in pool and c in pool for a, b, c in rows))
            self.assertIn(n-1, pool)

    def test_insufficient(self):
        places, xs, _ = toy(97, 4, 9, 5)
        self.assertFalse(check(97, 4, 9, 2, places, xs))
        self.assertFalse(check(91, 6, 9, 1, places, xs))
        with self.assertRaises(ValueError):
            toy(91, 6, 9, 10)


if __name__ == "__main__":
    unittest.main()
