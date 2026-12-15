"""Integer cross-checks for word lengths, bad-sample counts, and the loader."""

import json
from itertools import product
from math import gcd, isqrt
from pathlib import Path
import unittest

if __package__:
    from .order_sample import hit, profile, project, verify_known_q, widths
    from .order_examples import verify_prime, verify_composite
else:
    from order_sample import hit, profile, project, verify_known_q, widths
    from order_examples import verify_prime, verify_composite

CASES = json.loads((Path(__file__).parent / "bit-race-replay" /
                    "order-examples.json").read_text(encoding="utf-8"))


def load(n, z):
    """Explicit interpreter for the fixed first pass, counting each read and push."""
    tape = [(n >> j) & 1 for j in range(n.bit_length())]
    a, b, phase, time, i = [], [], 0, 0, 0
    for bit in tape:
        a.insert(0, bit)
        time += 2
        phase += 3
        if phase >= 8:
            phase -= 8
            b.insert(0, z[i])
            time += 2
            i += 1
    time += 1
    b.insert(0, z[i])
    time += 2
    b.insert(0, 1)
    time += 1
    return a, b, time, i + 1


class OrderTests(unittest.TestCase):
    def test_certificates(self):
        self.assertEqual(len({c["p"] for c in CASES["primes"]}), 16)
        for c in CASES["primes"]:
            row = verify_prime(c)
            self.assertTrue(row["conditional_F"])
            self.assertEqual(row["base_bits"], c["base"].bit_length())
            self.assertTrue(c["base"] ** 2 < c["p"])
            # Exercise the other possible word length on the large case.
            if c["bits"] >= 1024:
                w = 1 + (3*c["bits"])//8
                q, p = c["q"], c["p"]
                for z in (0, (1 << w)//3, (1 << w)-1):
                    x = pow((1 << w) + z, (p-1)//q, p)
                    if x != 1:
                        self.assertTrue(verify_known_q(p,q,x))

    def test_hostile_roots(self):
        self.assertEqual(len({c["n"] for c in CASES["composites"]}),5)
        certified = {c["q"] for c in CASES["primes"] if verify_prime(c)}
        for c in CASES["composites"]:
            self.assertIn(c["q"], certified)
            verify_composite(c)
            self.assertEqual(pow(c["fake"], c["q"], c["n"]), 1)
            self.assertTrue(hit(c["q"], (c["n"] - 1)//c["q"]))
            self.assertFalse(verify_known_q(c["n"],c["q"],c["fake"]))

    def test_no_prime_base_assumption(self):
        for c in CASES["primes"]:
            # The word zero has a power of two as base. It need not be prime.
            a, y = project(c["p"], c["q"], c["k"], 0)
            self.assertEqual(a & (a-1), 0)
            self.assertEqual(pow(y, c["q"], c["p"]), 1)
            if y != 1:
                self.assertTrue(verify_known_q(c["p"], c["q"], y))

    def test_widths(self):
        self.assertEqual([widths(2048,k)["random_bits"] for k in range(2,7)],
                         [540,625,668,692,708])
        for b in range(256, 8193):
            for k in range(2,7):
                row = widths(b,k)
                d, j = row["random_bits"], row["min_order_exponent"]
                self.assertLessEqual(2*d+2, b-1)
                self.assertGreaterEqual(2*d, b-j+8+4*b.bit_length())
                if b >= 1024:
                    stream = 1+(3*b)//8
                    self.assertLessEqual(d,stream)
                    self.assertLessEqual(2*stream+2, b-1)

    def test_loader(self):
        for b in [*range(26), 63,64,65,127,128,255,256,1024,2048]:
            d = 1+(3*b)//8
            n = (1 << b)-1 if b <= 1 else (1 << (b-1)) + (1 << (b-2))//3
            words = product([0,1],repeat=d) if d <= 8 else [[(i+1)%2 for i in range(d)]]
            for z in words:
                a, base, t, used = load(n,z)
                self.assertEqual(used,d)
                self.assertEqual(a,[(n >> i) & 1 for i in reversed(range(b))])
                self.assertEqual(base,[1] + list(reversed(z)))
                self.assertEqual(t,2*b+2*d+2)

    def test_small_ratio_counts(self):
        for p in range(5, 400):
            if any(p % x == 0 for x in range(2, isqrt(p)+1)):
                continue
            H = isqrt(p)
            for u in [1,2,(p-1)//2,p-1]:
                bad = [x for x in range(1,H) if pow(x,u,p)==1]
                keys = [(a * pow(b,-1,p) % p,gcd(a,b)) for a in bad for b in bad]
                self.assertEqual(len(keys),len(set(keys)))
                for k in range(1,H):
                    heavy = sum(g > k for _,g in keys)
                    self.assertLessEqual(k*heavy,H*H)
                    self.assertLessEqual(k*len(bad)**2,u*k*k+H*H)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            widths(255,2)
        c=CASES["primes"][0]
        with self.assertRaises(ValueError):
            project(c["p"], c["q"], c["k"], -1)
        with self.assertRaises(ValueError):
            profile(c["p"],2,c["k"])
        with self.assertRaises(ValueError):
            verify_prime(dict(c, proth_base=1))


if __name__ == "__main__":
    unittest.main()
