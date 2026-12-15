"""独立核对首尾块、范数系数、卷积余数及双模数短路径。"""

from math import gcd, isqrt
import unittest

from .lucas_parallel import replay, costs


def inspect_frame(k, n):
    """依次读取九个模数块，其他轨不参与判定。"""
    mask = (1 << k) - 1
    if not 0 <= n < 1 << (9*k):
        raise ValueError("九列窗口溢出")
    low, prev, clear = None, 0, True
    for i in range(9):
        digit = (n >> (k*i)) & mask
        if low is None:
            low = digit
        else:
            clear = clear and not prev
            prev = digit
    value = low + (prev << (8*k))
    x, y = isqrt(prev) << (4*k), isqrt(low // 19)
    hit = (clear and value == x*x + 19*y*y and value > 1 and gcd(2*y, value) == 1
           and value % 19 != 0 and pow(value, 6, 19) != 1)
    joint = hit and value % 7 in (3, 5) and pow(value, 9, 19) == 1
    return x, y, hit, joint


def vectors(n, x, y):
    bias = 1 << ((n.bit_length()+1)//2 + 1)
    u = [-2, -1, 4, -3, -5, 5, 3, -4, 1, 2] + [0]*9
    v = [0, -1, 0, 1, -1, -1, 1, 0, -1, 0] + [0]*9
    return [[bias+y*a+z*b for a, b in zip(u, v)] for z in (x, -x)]


class NormTests(unittest.TestCase):
    def check_slots(self, n, x, y):
        f, g = vectors(n, x, y)
        bias = f[-1]
        self.assertTrue(all(0 < z < 2*bias for z in f+g))
        self.assertEqual(f[10:]+g[10:], [bias]*18)
        for i in range(19):
            z = sum(f[j]*g[(i-j) % 19] for j in range(19))
            self.assertEqual(z % n, (19*bias*bias+4*y*y) % n)

    def test_candidates(self):
        hits = count = 0
        for k in range(8, 16):
            for a in range(1, min(30, isqrt((1 << k)-1)+1)):
                for b in range(1, isqrt(((1 << k)-1)//19)+1):
                    n = (a*a << (8*k))+19*b*b
                    x, y, hit, joint = inspect_frame(k, n)
                    self.assertEqual((x, y), (a << (4*k), b))
                    order = next((r for r in range(1, 19) if pow(n, r, 19) == 1), None)
                    self.assertEqual(hit, gcd(2*b, n) == 1 and order in (9, 18))
                    self.assertEqual(joint, hit and n % 7 in (3, 5) and order == 9)
                    if hit:
                        self.check_slots(n, x, y)
                    hits += hit
                    count += 1
        self.assertGreater(count, 3000)
        self.assertGreater(hits, 500)

    def test_misses(self):
        k = 13
        n = (1 << (8*k))+475
        self.assertTrue(inspect_frame(k, n)[3])
        for i in range(k, 8*k):
            self.assertFalse(inspect_frame(k, n ^ (1 << i))[2])
        for z in (0, 1, n-1, n+1, n+2, n-475, n+(1 << (8*k))):
            self.assertFalse(inspect_frame(k, z)[2])
        with self.assertRaises(ValueError):
            inspect_frame(k, 1 << (9*k))

    def test_large_composite(self):
        k = 16384
        n = (1 << (8*k))+475
        x, y, hit, joint = inspect_frame(k, n)
        self.assertEqual((n.bit_length(), n % 17, hit, joint), (131073, 0, True, True))
        self.check_slots(n, x, y)
        passed, t = replay(k, 9, 9, 8, n, 27, *vectors(n, x, y))
        self.assertTrue(passed)
        self.assertEqual(t.total, 9584878)
        self.assertEqual(sum(costs(k, 19, 9, 9)), 385901346)
        self.assertEqual((20*k+8)*9+4, 2949196)


if __name__ == "__main__":
    unittest.main()
