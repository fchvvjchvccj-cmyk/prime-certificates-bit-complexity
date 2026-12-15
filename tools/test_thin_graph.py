import unittest
from tools.thin_graph import distinct_residues, bound


class ThinTests(unittest.TestCase):
    def test_reuse_residues(self):
        n = (1 << 127) - 1
        values = {0: 1, 1: 2, 2: 6, 3: 30, 4: n+6, 5: 42}
        edges = {2: (1, 0), 3: (2, 1), 5: (3, 2), 7: (5, 4)}
        self.assertEqual(distinct_residues(n, 7, values, edges, 3), {1, 2, 6, 30, 42})

    def test_boundary(self):
        obj = bound(131072, 42372685)
        self.assertEqual(obj["distinct_endpoints_at_least"], 21186343)
        self.assertGreater(obj["full_writes_at_least"], 131072**2)

    def test_preconditions(self):
        v = {0: 1, 1: 2, 2: 4, 3: 5}
        for n, e, d in [(97, {2: (1, 0)}, 2),
                         (65537, {2: (1, 0), 4: (2, 0)}, 2),
                         (65537, {5: (1, 0)}, 2),
                         (65537, {5: (3, 0)}, 1)]:
            with self.assertRaises(ValueError):
                distinct_residues(n, 5, v, e, d)


if __name__ == "__main__":
    unittest.main()
