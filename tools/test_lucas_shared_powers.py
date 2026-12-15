"""独立回放前驱下标，核对共享链的目标、费用与模幂。"""

import unittest
from itertools import combinations
from math import gcd, prod

if __package__:
    from .lucas_shared_powers import build_chain, chain_lower_bound, operation_bound
    from .lucas_snowball import _odd_program, vector_program, vector_bound
else:
    from lucas_shared_powers import build_chain, chain_lower_bound, operation_bound
    from lucas_snowball import _odd_program, vector_program, vector_bound


class SharedChainTests(unittest.TestCase):
    def check_chain(self, m, factors, base=-7, modulus=35, strategy="binary"):
        chain = build_chain(m, factors, strategy=strategy)
        values = [1]
        for i, j in chain.parents:
            self.assertTrue(0 <= i < len(values) and 0 <= j < len(values))
            values.append(values[i] + values[j])
        self.assertEqual(tuple(values), chain.exponents)
        self.assertEqual(len(values), len(set(values)))
        self.assertEqual(values[chain.m_index], m)
        self.assertGreaterEqual(len(chain.parents), chain_lower_bound(m, factors))
        qs = set(factors)
        self.assertEqual({q: values[i] for q, i in chain.quotient_indices},
                         {q: m // q for q in qs})
        self.assertLessEqual(len(chain.parents), 4 * m.bit_length() * (len(qs).bit_length() + 1))
        self.assertEqual(chain.mod_powers(base, modulus),
                         (pow(base, m, modulus), {q: pow(base, m // q, modulus) for q in qs}))
        return chain

    def check_costs(self, m, qs, base=-7, modulus=35):
        def log(n):
            return n.bit_length() - 1

        def binary(n):
            return log(n) + n.bit_count() - 1

        def cost(c):
            return len(c.parents), c.squarings

        chains = {}
        for strategy in ("binary", "fused", "heap", "best", "safe", "hybrid", "hybrid_safe"):
            c = self.check_chain(m, qs, base, modulus, strategy)
            self.assertLessEqual(len(c.parents), operation_bound(m, qs, strategy))
            chains[strategy] = c
        original, fused, heap, best, safe, hybrid, strict = chains.values()
        self.assertLessEqual(len(hybrid.parents), len(best.parents))
        self.assertLessEqual(strict.squarings, best.squarings)
        self.assertLessEqual(len(strict.parents) - strict.squarings, len(best.parents) - best.squarings)
        self.assertLessEqual(safe.squarings, original.squarings)
        self.assertLessEqual(len(safe.parents) - safe.squarings, len(original.parents) - original.squarings)
        self.assertEqual(cost(best), min(map(cost, (original, fused, heap))))
        if not qs:
            self.assertEqual(len(best.parents), binary(m))
            return
        p, k = prod(set(qs)), len(set(qs))
        d = (k - 1).bit_length()
        fixed = binary(m // p) + binary(min(qs))
        self.assertLessEqual(len(fused.parents) + 2 * (k - 1), fixed + 2 * log(p) * d)
        self.assertLessEqual(len(heap.parents) + log(min(qs)), fixed + log(p) * (d + 1))
        self.assertLessEqual(2 * (heap.squarings - log(m // p) - log(min(qs))) + log(min(qs)),
                             log(p) * (d + 1))

    def test_small_inputs(self):
        # 用筛法取得不同素因子，独立于构链算法。
        factors = [[] for _ in range(8193)]
        for p in range(2, len(factors)):
            if not factors[p]:
                for n in range(p, len(factors), p):
                    factors[n].append(p)
        for m in range(1, len(factors)):
            self.check_costs(m, factors[m])

    def test_subsets_and_reuse(self):
        for k in range(6):
            for qs in combinations([2, 3, 5, 7, 11], k):
                self.check_costs(2 * 3 * 5 * 7 * 11 * 13, qs, 17, 101)
        self.assertEqual(build_chain(60, [5, 2, 3, 2]), build_chain(60, [2, 3, 5]))
        self.check_costs(60, [2, 3, 5, 2], 0, 1)
        self.check_costs(2**2048 * 15, [2, 3, 5], 3, 101)
        self.check_costs(72, [4, 6])
        self.check_costs(36, [2, 3, 6])
        self.check_costs(3 * 5 * (2**521 - 1), [3, 5, 2**521 - 1], 6, 63)

    def test_savings_and_fallback(self):
        for s in (0, 1, 12, 200):
            m = 30 << s
            for strategy, squares, other in (("binary", 6, 4), ("heap", 4, 3), ("best", 4, 3)):
                c = self.check_chain(m, [2, 3, 5], 3, m + 1, strategy)
                self.assertEqual((c.squarings, len(c.parents) - c.squarings), (squares + s, other))
        self.assertEqual(build_chain(39, [3, 13], strategy="best"), build_chain(39, [3, 13]))
        self.assertEqual(len(build_chain(39, [3, 13], strategy="fused").parents), 8)

    def test_pair_accounting(self):
        # 分叉产生的指数至多为 max(x,y)，后续补回 xy 的每个指数都更大。
        for x, y in combinations(range(2, 80), 2):
            c = build_chain(x * y, [x, y], strategy="fused")
            pairs = [ij for e, ij in zip(c.exponents[1:], c.parents) if e <= y]
            self.assertEqual(sum(i == j for i, j in pairs), y.bit_length() - 1)
            self.assertEqual(sum(i != j for i, j in pairs),
                             (x | y).bit_count() - 1 - int(x & y == 0))

    def test_hybrid(self):
        qs = [2, 5, 23]
        c = self.check_chain(460, qs, 3, 461, "hybrid")
        self.assertEqual(len(c.parents), chain_lower_bound(460, qs))
        self.assertEqual(len(c.parents), 11)
        self.assertEqual(len(build_chain(460, qs, strategy="best").parents), 13)
        self.assertEqual(c.parents[-1], (c.m_index - 1,) * 2)
        for k in (1, 2, 5, 12, 13, 18):
            factors = list(range(2, 2 + k))
            self.check_costs(prod(factors) * (2**72 + 255), factors)
        self.check_costs(2**1024 - 1, [])
        self.check_costs((2**521 - 1) * (2**127 - 1), [2**521 - 1, 2**127 - 1])
        self.check_costs(2 * (2**521 - 1), [2, 2**521 - 1])

    def test_joint_programs(self):
        def check(program, targets):
            seen = {1}
            for e in sorted(program):
                i, j = program[e]
                self.assertIn(i, seen)
                self.assertIn(j, seen)
                self.assertEqual(e, i + j)
                seen.add(e)
            self.assertTrue(set(targets) <= seen)

        for targets in [*combinations(range(1, 24), 3), (1,), (4, 4, 4),
                        (795, 582), (257, 511, 1023, 2047), (2**300 - 1, 2**256 + 7)]:
            check(_odd_program(targets), targets)
            for width in range(1, 5):
                p = vector_program(targets, width)
                check(p, targets)
                self.assertLessEqual(len(p), vector_bound(len(targets), max(targets).bit_length(), width))

    def test_snowball(self):
        inputs = [(1, []), (2**127 - 1, []), (72, [6, 4, 6]), (36, [2, 3, 6]),
                  (460, [2, 5, 23]), (2**200 * 15, [2, 3, 5])]
        primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
        inputs += [(prod(primes[:k]), primes[:k]) for k in range(1, 17)]
        inputs += [(m, [q for q in primes if m % q == 0]) for m in range(1, 513)]
        improved = False
        for m, qs in inputs:
            old = build_chain(m, qs, strategy="hybrid")
            for method in ("snow", "snow_safe"):
                c = self.check_chain(m, qs, base=-6, modulus=33, strategy=method)
                self.assertLessEqual(len(c.parents), operation_bound(m, qs, method))
                self.assertLessEqual(len(c.parents), len(old.parents))
                improved |= len(c.parents) < len(old.parents)
                if method == "snow_safe":
                    self.assertLessEqual(c.squarings, old.squarings)
                    self.assertLessEqual(len(c.parents) - c.squarings, len(old.parents) - old.squarings)
                if 2 in qs:
                    self.assertEqual(c.lucas_conditions(-6), old.lucas_conditions(-6))
        self.assertTrue(improved)

    def test_invalid_inputs(self):
        with self.assertRaises(ValueError):
            build_chain(15, [3, 5]).lucas_conditions(2)
        with self.assertRaises(ValueError):
            build_chain(1, [], strategy="invalid")
        for m, qs in [(0, []), (-1, []), (5, [0]), (5, [1]), (6, [2, 5]), (12, [4, 6])]:
            with self.assertRaises(ValueError):
                build_chain(m, qs)
        with self.assertRaises(ValueError):
            build_chain(1, []).mod_powers(2, 0)

    def test_lucas_conditions(self):
        # 对素数和合数都与未优化的完整条件比较，包含非单位、负底数及伪素数。
        for n in [*range(3, 1024, 2), 1105, 1729, 2047, 3215031751]:
            m = n - 1
            qs = [2] + [p for p in (3, 5, 7, 11, 13, 17, 19) if m % p == 0]
            for method in ("binary", "heap", "fused", "best", "safe", "hybrid", "hybrid_safe"):
                chain = build_chain(m, qs, strategy=method)
                for a in (-7, 0, 1, 2, 3, 5, n - 1, n + 1):
                    expected = pow(a, m, n) == 1 and all(
                        gcd(pow(a, m // q, n) - 1, n) == 1 for q in qs)
                    self.assertEqual(chain.lucas_conditions(a), expected)
        # 只给部分因子时，合数也可能通过所给的条件。
        self.assertTrue(build_chain(14, [2]).lucas_conditions(14))


if __name__ == "__main__":
    unittest.main()
