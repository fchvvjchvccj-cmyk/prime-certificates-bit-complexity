from random import Random
import unittest

from tools.gram_budget import minimum_labels, bound
from tools.relation_graph import determinant, find, trial_prime


def check_graph(test, edges):
    d = abs(determinant(edges))
    if d <= 5 or not trial_prime(d):
        return False
    m = len(edges)
    gram = []
    for i, (a, b, c) in enumerate(edges):
        test.assertEqual(len({a, b, c}), 3)
        row = [int(k in (a, b)) - int(k == c) for k in range(m)]
        gram.append([row[x] + row[y] - row[z] for x, y, z in edges])
        test.assertEqual(gram[i][i], 3)
    for a in range(m):
        test.assertTrue(any(gram[a][b] and (gram[a][c] or gram[b][c])
                            for b in range(m) for c in range(m)
                            if a != b and b != c and a != c))
    test.assertLessEqual(d*d*5**m, 14**m)
    return True


class GramTests(unittest.TestCase):
    def test_small_cyclic_examples(self):
        for p in (23, 47):
            self.assertTrue(check_graph(self, find(p)["triples"]))

    def test_many_graphs(self):
        rng = Random(0xC0DE)
        count = 0
        for m in range(4, 14):
            for _ in range(350):
                edges = [tuple(rng.sample(range(m), 3)) for _ in range(m)]
                count += check_graph(self, edges)
        self.assertGreater(count, 10)

    def test_exact_rounding(self):
        self.assertLess(14**35, 5**35 * 2**52)
        for b in range(2048, 20000):
            m = minimum_labels(b)
            self.assertLess(35*b, 52*m + 105)
            self.assertGreaterEqual(35*b, 52*(m-1) + 105)
            self.assertLess(2*b + 30, 3*m)
        with self.assertRaises(ValueError):
            minimum_labels(2047)

    def test_actual_caps(self):
        for k in (16384, 17003, 32768):
            for b in (8*k, 8*k+1, 9*k-2, 9*k-1, 1000*k):
                for c in (0, b):
                    row = bound(b, k, c)
                    self.assertGreater(row["excess_at_least"], 0)
                    self.assertGreater(row["labels_at_least"], row["full_labels_affordable"])
                    self.assertLess(row["bits_per_label_at_most"], b)


if __name__ == "__main__":
    unittest.main()
