from fractions import Fraction
import unittest

from tools.exact_race import retry_cost
from tools.octant import allowance, encode, decode, run_gate


class OctantTests(unittest.TestCase):
    def test_bijection(self):
        for k in range(6, 12):
            for a in range(8):
                other = (1 << (4 * k + 1)) - a - 1
                cells = [encode(k, r, a, other) for r in range(1 << k)]
                self.assertEqual(len(set(cells)), 1 << k)
                for r, col in enumerate(cells):
                    self.assertEqual(decode(k, col, a), (r, other))

    def test_all_prefixes(self):
        for a in range(8):
            bills = {2: 0, 3: 0, 4: 0, 8: 0}
            for w in range(256):
                x = 8 * (256 + w) + 3
                col = encode(8, x % 256, a, 39)
                stack = (1,) + tuple((col >> j) & 1 for j in range(41)) + (0,)
                ok, cost, rest = run_gate(stack)
                self.assertEqual(ok, w % 8 == a)
                self.assertEqual(rest, stack if ok else stack[cost:])
                bills[cost] += 1
            self.assertEqual(bills, {2: 128, 3: 64, 4: 32, 8: 32})

    def test_worst_selected_failures(self):
        row = allowance(131072)
        fee = row["regimes"]["fixed"]
        # One of sixteen selected words fails at the full selected price.
        outcomes = [(False, 4)] * 112 + [(j != 0, fee["selected_time"] + 8)
                                        for j in range(16)]
        g = retry_cost(row["U"], row["H"], outcomes)
        self.assertEqual(g, Fraction(fee["expected_upper"]))
        self.assertLess(g, row["U"])
        self.assertEqual(fee["success_above"], "15/128")

    def test_rare_cost(self):
        for k in (16384, 17003, 32768):
            for b in (8 * k, 8 * k + 1, 16 * k - 2, 16 * k - 1, 1000 * k):
                row = allowance(b, k, 31)
                fee = row["regimes"]["rare"]
                self.assertEqual(Fraction(fee["expected_upper"]), Fraction(
                    b * (8 * row["H"] + 36 + 11 * b**2 // 20), b - 4))
                self.assertEqual(row["composite_limit"] + row["H"] + 9,
                                 row["V"] + 31 + row["random_bits"])
                for entry in row["regimes"].values():
                    self.assertGreater(Fraction(entry["generator_slack"]), 0)
                    self.assertGreater(entry["verifier_slack"], 0)

    def test_invalid(self):
        for call in (lambda: encode(5, 0, 0, 0), lambda: encode(6, 1, 8, 0),
                     lambda: decode(6, 1 << 31, 0), lambda: run_gate((0, 0, 0, 0)),
                     lambda: allowance(131071)):
            with self.assertRaises(ValueError):
                call()


if __name__ == "__main__":
    unittest.main()
