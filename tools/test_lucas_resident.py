"""逐位模拟整帧读写和两栈交付。表的数学作用由算术计算代替，不生成整张表。"""

import random
import unittest

from .lucas_sweep import replay


def frame(k, cols, x, n):
    mask = (1 << k)-1
    return "".join(f"1{(x >> (k*i)) & mask:0{k}b}{(n >> (k*i)) & mask:0{k}b}"
                   + "0"*(k+1) for i in range(cols))+"0"


def read(k, cols, a):
    x = n = 0
    for i in range(cols):
        if a.pop() != "1":
            raise AssertionError("三轨列标记缺失")
        x |= int("".join(a.pop() for _ in range(k)), 2) << (k*i)
        n |= int("".join(a.pop() for _ in range(k)), 2) << (k*i)
        if any(a.pop() != "0" for _ in range(k+1)):
            raise AssertionError("工作轨或标志未清零")
    return x, n


def resident(k, cols, x, n, length, fixed, move):
    left, right = list("0110"), list("10011")
    a, b = left+list(reversed(frame(k, cols, x, n))), right.copy()
    if not fixed:
        b.extend("0"+"1"*(length-1))
    before = len(a)
    z, modulus = read(k, cols, a)
    steps = before-len(a)
    assert (z, modulus) == (x, n)
    radix = 1 << (k*cols)
    neg = -pow(n, -1, radix)
    scale = radix % n
    hit = False
    used = 0
    for i in range(length):
        if not fixed:
            bit = b.pop()
            assert (bit == "1") == (i < length-1)
            steps += 2
        if not hit:
            sq = z*z
            z = (sq+(sq*neg % radix)*n) >> (k*cols)
            used += 1
            hit = z % n in (scale, (-scale) % n)
    if move:
        if a.pop() != "0":
            raise AssertionError("原栈帧尾错误")
        b.append("0")
        steps += 2
    for bit in reversed(frame(k, cols, z, n)[:-1]):
        (b if move else a).append(bit)
        steps += 1
    assert read(k, cols, b if move else a) == (z, n)
    if (b if move else a).pop() != "0":
        raise AssertionError("交付栈帧尾错误")
    assert (a, b) == (left, right)
    return z, used, steps


class ResidentTests(unittest.TestCase):
    def test_comparison(self):
        rng = random.Random(2301)
        for cols in (2, 3, 8, 9, 10, 11, 12):
            for k in (5, 8, 17):
                n = (1 << (k*cols-2))-1
                for x in (0, n, n-1, n+1, 2*n-1, rng.randrange(2*n)):
                    r = 1 << (k*cols)
                    v = x*pow(r, -1, n) % n
                    length = rng.randrange(1, 10)
                    first = next((i for i in range(1, length+1)
                                  if pow(v, 1 << i, n) in (1, n-1)), length)
                    ref, _ = replay(x, n, k, cols, first)
                    for fixed in (False, True):
                        for move in (False, True):
                            z, used, ticks = resident(k, cols, x, n, length, fixed, move)
                            self.assertEqual((z, used), (ref, first))
                            self.assertEqual(z % n, r*pow(v, 1 << first, n) % n)
                            self.assertEqual(ticks, 2*((3*k+2)*cols+move+(not fixed)*length))

    def test_long(self):
        n = (1 << 131072)-1
        for fixed, price in ((False, 1146916), (True, 884772)):
            z, used, steps = resident(16384, 9, 0, n, 131072, fixed, False)
            self.assertEqual((z, used, steps), (0, 131072, price))
            x = (1 << (65536+16384*9)) % n
            z, used, steps = resident(16384, 9, x, n, 131072, fixed, True)
            self.assertEqual((z % n, used, steps), ((1 << (16384*9)) % n, 1, price+2))

    def test_split(self):
        for n, x, h, p, q, expected in [
                (14299, 997, 65, 13, 5, False),
                (604462909855043753607169, 106219499826540945323278, 259, 7, 37, True)]:
            def delta(m):
                v, w = 2, x
                for _ in range(h//m):
                    v, w = w, (x*w-v) % n
                return (v-2) % n
            a = list("001")+list(reversed(frame(32, 3, x, n)))
            b = list("110")
            before = len(a)
            self.assertEqual(read(32, 3, a), (x, n))
            reads = before-len(a)
            base = len(a)+len(b)
            b.extend(reversed(frame(32, 3, delta(q), n)))
            a.extend(reversed(frame(32, 3, delta(p), n)[:-1]))
            self.assertEqual(reads+len(a)+len(b)-base, 883)
            first, second = read(32, 3, a), read(32, 3, b)
            self.assertEqual((first, second), ((delta(p), n), (delta(q), n)))
            self.assertEqual(bool(first[0]*second[0] % n), expected)
            self.assertEqual((a, b), (list("0010"), list("1100")))
