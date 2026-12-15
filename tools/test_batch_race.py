import random
import unittest
from itertools import product

from .batch_race import example, run, sweep
from .degree_race import demos
from .projective_race import all_slots, bits, compress, digits, width


class BatchTests(unittest.TestCase):
    def one(self, k, columns, rounds, n, x, y, ref=0):
        z = run(k, columns, rounds, n, x, y, ref)
        h = len(x)
        expected = [0] * h
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                expected[(i+j) % h] += a * b
        r = expected[ref]
        self.assertEqual(z.slots, tuple(expected))
        self.assertEqual(z.equal, all((v-r) % n == 0 for v in expected))
        self.assertEqual(z.steps, (columns+2)*sweep(h, k, columns))
        self.assertEqual(z.product_steps, rounds*z.layout_steps)
        self.assertEqual(z.reduction_steps, (columns-rounds)*z.layout_steps)
        for v, t in zip(expected, z.after):
            self.assertEqual((v-r) % n == 0, t == r or t == r+n)
            self.assertTrue(-n < t-r < 2*n)
        return z

    def test_all_small(self):
        for x in product(range(4), repeat=2):
            for y in product(range(4), repeat=2):
                for ref in range(2):
                    for n in (5, 9):
                        self.one(2, 3, 1, n, x, y, ref)

    def test_signed_and_composite(self):
        x = (1, 0, 0)
        for ref in range(3):
            yes = self.one(2, 4, 2, 15, x, (2, 47, 17), ref)
            no = self.one(2, 4, 2, 15, x, (2, 46, 17), ref)
            self.assertTrue(yes.equal)
            self.assertFalse(no.equal)
            self.assertEqual(yes.steps, no.steps)

    def test_large_carries(self):
        rng = random.Random(379)
        for k, h in ((2, 3), (4, 5), (17, 7), (36, 13)):
            base = 1 << k
            for _ in range(12):
                x = [rng.randrange(base**3) for _ in range(h)]
                y = [rng.randrange(base**4) for _ in range(h)]
                self.one(k, 9, 3, base**3-1, x, y, rng.randrange(h))
            self.one(k, 9, 3, base**3-1, [base**3-1]*h, [base**4-1]*h)

    def test_zero_late_and_single(self):
        self.assertTrue(self.one(2, 4, 3, 1, (0,), (255,)).equal)
        self.assertTrue(self.one(2, 4, 3, 15, (16, 0), (3, 3)).equal)
        self.assertTrue(self.one(2, 4, 3, 15, (0, 0), (255, 254)).equal)
        self.assertTrue(self.one(2, 4, 3, 1, (1,), (255,)).equal)

    def test_projective_samples(self):
        for n, h, piece in demos():
            f, g = compress(n, piece.left), compress(n, piece.right)
            a, b = (bits(n.bit_length(), len(t)-1) for t in (f, g))
            x, y = digits(f, h, a), digits(g, h, b)
            w = width(h, a, b)
            k, rounds = 2, (a+3)//2
            columns = rounds + (w+1)//2
            z = self.one(k, columns, rounds, n, x, y)
            self.assertEqual(z.slots, all_slots(x, y, w))
            self.assertTrue(z.equal)

    def test_reject_bad_frames(self):
        for args in [(2, 2, 0, 3, [1], [1]), (2, 2, 2, 3, [1], [1]),
                     (2, 2, 1, 2, [0], [0]), (2, 2, 1, 3, [4], [1]),
                     (2, 2, 1, 3, [1], [14]), (2, 2, 1, 3, [1], [1, 2]),
                     (2, 2, 1, 3, [1], [1], 1), (2, 3, 2, 3, [4], [16]),
                     (2, 2, 1, 3, [1, 0], [0, 12]), (2, 2, 1, 3, [3], [15]),
                     (1, 2, 1, 1, [], [])]:
            with self.assertRaises(ValueError):
                run(*args)

    def test_prices(self):
        for h, total in [(13, 440412728), (17, 572535992), (19, 638597624)]:
            r = example(h, 1)
            self.assertEqual(r["total"], total)
            self.assertEqual(r["product"]+r["repack"]+r["cancellation"]+r["vote"], total)
        self.assertEqual(example(19, 1)["product"], 364912928)
        with self.assertRaises(ValueError):
            example(13, 1, 20, 32)


if __name__ == "__main__":
    unittest.main()
