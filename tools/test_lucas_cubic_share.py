"""在云端核对主理想、射影验算及固定宽度二栈标量内核。"""
from itertools import product
from math import gcd
import unittest

import lucas_cubic_share as share

ref = share.ref


def minors(x, y, n):
    return all((x[i]*y[j]-x[j]*y[i]) % n == 0
               for i, j in ((0, 1), (0, 2), (1, 2)))


def project(n, t, v, c, d):
    ref.n, ref.t = n, t
    return minors(ref.power(v, c), ref.sig(ref.power(v, d)), n)


class Stack:
    # 每行九十六个物理位。此处只使用模数、两输入、累积、候补与游标。
    def __init__(self, n, x, y):
        self.rows = n.bit_length()+1
        self.frame = 1+97*self.rows
        self.a = [0]
        self.b = []
        self.ops = 0
        self.bit = 0
        for i in reversed(range(self.rows)):
            row = [(z >> i) & 1 for z in (n, x, y)]+[0]*93
            self.a.extend(row[::-1])
            self.a.append(1)

    def scan(self, f, back):
        before = self.ops
        for source, dest, fn in ((self.a, self.b, f), (self.b, self.a, back)):
            dest.append(0)
            first = True
            self.ops += 1
            while True:
                self.ops += 1
                if not source.pop():
                    break
                row = [source.pop() for _ in range(96)]
                fn(row, first)
                dest.extend(row[::-1])
                dest.append(1)
                first = False
                self.ops += 193
            assert not source and len(dest) == self.frame
        assert self.ops-before == 4*self.frame

    def value(self):
        return sum(self.a[-2-i*97-3] << i for i in range(self.rows))

    def modular(self, left, right, minus=False, shift=False, use=True):
        carry = amend = 0
        after = 0

        def f(r, first):
            nonlocal carry, amend
            if shift and r[5]:
                self.bit = r[2]
                self.last = first
            v = r[right] if use else 0
            carry, r[3] = divmod(r[left]+(-v if minus else v)+carry, 2)
            amend, r[4] = divmod(r[3]+(r[0] if minus else -r[0])+amend, 2)

        def back(r, _):
            nonlocal after
            if (minus and carry < 0) or (not minus and amend == 0):
                r[3] = r[4]
            if shift:
                r[5], after = after, r[5]
        self.scan(f, back)

    def multiply(self):
        def init(r, first):
            r[5] = int(first)
            r[3] = 0
        self.scan(lambda *_: None, init)
        self.last = False
        while not self.last:
            self.modular(3, 3, shift=True)
            self.modular(3, 1, use=self.bit)
        return self.value()


class Tests(unittest.TestCase):
    def tearDown(self):
        ref.n, ref.t = share.N, 1

    def test_ring_ideals(self):
        # 重素因子及非既约底环。比较最大公因数而非只比较是否可逆。
        for n in (9, 25, 27, 45, 49, 63, 81, 125, 343):
            for m in (3, 5, 7, 9, 15, 21):
                roots = [i for i in range(n) if pow(i, m, n) == 1]
                for x, y in product(roots, repeat=2):
                    for k in (2, 4, 5, 8, 11):
                        if gcd(k, m) == 1:
                            self.assertEqual(gcd(pow(x, k, n)-pow(y, k, n), n), gcd(x-y, n))
                    d = gcd(abs(x-y), m)
                    self.assertEqual(gcd(pow(x, x, n)-pow(x, y, n), n), gcd(pow(x, d, n)-1, n))

    def test_false_shortcuts(self):
        # 迹不保持相等于固定常数。未验证顶层便直接用指数差也会误判。
        self.assertEqual(pow(2, 5, 31), 1)
        self.assertNotEqual((2+pow(2, -1, 31)) % 31, (4+pow(4, -1, 31)) % 31)
        self.assertEqual(gcd(2, 3), 1)
        self.assertNotEqual(gcd(2**2-1, 9), gcd(2-1, 9))
        self.assertEqual(3*3 % 9, 0)
        self.assertTrue(minors((1, 0, 0), (1, 0, 0), 91))

    def test_chart_and_repetition(self):
        # 无需预设输入是素数。对小模数穷举图册并检查每个素因子的方向。
        hits = 0
        for n in range(5, 85):
            for l in (7, 13, 19):
                if (n*n+n+1) % l:
                    continue
                c, d = ref.eisen(l, n)
                for t in range(3):
                    if gcd(n, t*t+3*t+9) != 1:
                        continue
                    for a, z in product(range(n), repeat=2):
                        if project(n, t, (a, 1, z), c, d):
                            hits += 1
                            for p in range(2, n+1):
                                if n % p == 0 and ref.prime_small(p):
                                    self.assertIn(p % l, (1, n % l, n*n % l))
        self.assertGreater(hits, 0)
        # 一个七阶的射影点也通过四十九阶顶层，故不能跳过重复因子的降阶。
        n = next(n for n in range(5, 300) if ref.prime_small(n) and (n*n+n+1) % 49 == 0)
        ref.n = n
        t = next(i for i in range(n) if ref.oriented(i))
        c, d = ref.eisen(7, n)
        j, k = ref.eisen(49, n)
        v = next((a, 1, z) for a, z in product(range(n), repeat=2)
                 if project(n, t, (a, 1, z), c, d))
        self.assertTrue(project(n, t, v, j, k))
        print("chart hits", hits, "repeated counterexample", n, t, v, (c, d), (j, k))

    def test_stack(self):
        for n in (3, 7, 9, 13):
            for x, y in product(range(n), repeat=2):
                st = Stack(n, x, y)
                st.modular(1, 2)
                self.assertEqual(st.value(), (x+y) % n)
                st.modular(1, 2, minus=True)
                self.assertEqual(st.value(), (x-y) % n)
                self.assertEqual(st.multiply(), x*y % n)
                self.assertEqual(st.ops, (3+2*st.rows)*4*st.frame)
        st = Stack(share.N, share.N-1, share.N-2)
        self.assertEqual(st.multiply(), 2)
        self.assertEqual(st.ops, (1+2*st.rows)*4*st.frame)


if __name__ == "__main__":
    unittest.main()
