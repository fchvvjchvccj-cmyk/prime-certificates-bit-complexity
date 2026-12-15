import unittest
from math import gcd, isqrt
from tools.short_seeds import profile, admissible, cycle, check, smooth


class SeedTests(unittest.TestCase):
    def test_symbolic_scale(self):
        for b in range(2048, 24000):
            row = profile(b)
            self.assertGreater(row["exponent_saved"], 0)
            self.assertEqual(3*row["T_exponent"] + row["J_exponent"],
                             b + 2*b.bit_length())
        self.assertEqual(profile(131072)["T_exponent"], 37461)
        self.assertEqual(profile(131072)["exponent_saved"], 6231)
        with self.assertRaises(ValueError):
            profile(1024)

    def test_anchored_cycle(self):
        for p in (73, 79, 83, 97, 101, 127):
            self.assertTrue(admissible(p, 72, 1, 8))
            ok = False
            for b in range(2, 16):
                xs, edges = cycle(p, b)
                if check(p, 72, 1, 8, xs, edges, len(edges)-1, 1):
                    ok = True
                    break
            self.assertTrue(ok, p)
            self.assertFalse(check(p, 72, 1, 8, xs, edges, len(edges)-1, 2))
            broken = edges[:-1] + edges[:1]
            self.assertFalse(check(p, 72, 1, 8, xs, broken, len(edges)-1, 1))

    def test_composites(self):
        for n in range(73, 181):
            if all(n % j for j in range(2, isqrt(n)+1)):
                continue
            for b in (2, 3, 5):
                xs, edges = cycle(n, b)
                self.assertFalse(check(n, 72, 1, 8, xs, edges, len(edges)-1, 1))

    def test_interval_losses(self):
        for t, j, s in [(72, 1, 8), (256, 1, 4), (1024, 2, 3)]:
            self.assertTrue(admissible(1000, t, j, s))
            for b in (0, t//2, t, t*j):
                lost = sum(not smooth(b+i, t) for i in range(1, t+1))
                self.assertLessEqual(2*s*lost, (s-1)*t)

    def test_composite_ring_moment(self):
        for m in (25, 35, 49, 77):
            t = 4
            f = [int(x % 3 == 1) - int((2*x % m) % 3 == 1) for x in range(m)]
            self.assertEqual(sum(f), 0)
            self.assertTrue(all(gcd(i, m) == 1 for i in range(1, t+1)))
            total = sum(sum(f[(x+c*i) % m] for i in range(1, t+1))**2
                        for c in range(m) for x in range(m))
            self.assertEqual(total, t*m*sum(v*v for v in f))


if __name__ == "__main__":
    unittest.main()
